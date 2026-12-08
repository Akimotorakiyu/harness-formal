/-!
# goose 的设计思想：一个可机器检查的形式化

对象：[aaif-goose/goose](https://github.com/aaif-goose/goose)（v1.62.0，
commit `f49f860f`）。goose 由两层组成：

- **oi-kit**：可组合的状态机 + operation 契约；
- **goose**：桌面/CLI agent、MCP extensions、permission 模式与 approval 流程。

本文件形式化六组主张：

1. **状态机**：每一步从列表顶部重新尝试；operation 可以 `notApplicable`、
   `applied`、`yielded`、`yieldedWith`；后三者决定是否继续/保存 effects。
2. **permission 模式**：`auto` 全允许；`approve` 与 `smart_approve` 先查用户
   permission（Never > Always > Ask）；`smart_approve` 再允许只读注解，
   扩展管理工具强制询问，其余交给只读检测。
3. **approval**：`allow` / `deny` / `ask` 三值；deny/ask 不执行，allow 才把请求
   标记为 seen；确认回答只在 allow 时放行，deny/cancel 写回错误。
4. **extension allowlist**：未在 extension allowlist 内或不在 extension tools 内的
   工具调用不会执行。
5. **子 agent 隔离**：只有 user session 能派生 subagent；subagent 必须带
   `parent_session_id` 才能被父 session 启动。
6. **permission 持久化语义**：AlwaysAllow/AlwaysDeny 才写回 permission store；
   AllowOnce/DenyOnce 不持久化。

不形式化：Rust async runtime、MCP 传输、SQLite/session 存储、LLM 只读检测的
模型质量、真实 sandbox/syscall、UI/ACP 协议。这里证明的是状态机与策略层。
-/

namespace Goose

/-! ## 1. oi-kit 状态机 -/

inductive StepResult (E : Type) where
  | notApplicable
  | applied (effects : List E)
  | yielded
  | yieldedWith (effects : List E)
  deriving Repr

/-- operation 对当前 session 的一次尝试。 -/
structure Step (S E : Type) where
  run : S → StepResult E

/-- 从列表顶部开始，返回第一个非 `notApplicable` 的结果；全部不适用则 yield。 -/
def firstApplicable {S E : Type} (steps : List (Step S E)) (s : S) : StepResult E :=
  match steps with
  | [] => .yielded
  | st :: rest =>
      match st.run s with
      | .notApplicable => firstApplicable rest s
      | r => r

@[simp] theorem firstApplicable_nil {S E : Type} (s : S) :
    firstApplicable ([] : List (Step S E)) s = .yielded := rfl

theorem firstApplicable_notApplicable {S E : Type} (st : Step S E)
    (rest : List (Step S E)) (s : S) (h : st.run s = .notApplicable) :
    firstApplicable (st :: rest) s = firstApplicable rest s := by
  simp [firstApplicable, h]

theorem firstApplicable_applied {S E : Type} (st : Step S E)
    (rest : List (Step S E)) (s : S) (es : List E)
    (h : st.run s = .applied es) :
    firstApplicable (st :: rest) s = .applied es := by
  simp [firstApplicable, h]

theorem firstApplicable_yielded {S E : Type} (st : Step S E)
    (rest : List (Step S E)) (s : S) (h : st.run s = .yielded) :
    firstApplicable (st :: rest) s = .yielded := by
  simp [firstApplicable, h]

theorem firstApplicable_yieldedWith {S E : Type} (st : Step S E)
    (rest : List (Step S E)) (s : S) (es : List E)
    (h : st.run s = .yieldedWith es) :
    firstApplicable (st :: rest) s = .yieldedWith es := by
  simp [firstApplicable, h]

/-- 所有 operation 都不适用时，状态机直接 yield。 -/
theorem firstApplicable_all_notApplicable {S E : Type} :
    ∀ (steps : List (Step S E)) (s : S),
      (∀ st ∈ steps, st.run s = .notApplicable) →
      firstApplicable steps s = .yielded
  | [], _, _ => rfl
  | st :: rest, s, h => by
      have hst : st.run s = .notApplicable := h st (by simp)
      rw [firstApplicable_notApplicable st rest s hst]
      exact firstApplicable_all_notApplicable rest s (by
        intro x hx
        exact h x (by simp [hx]))

/-- 按顺序应用 effects。 -/
def applyEffects {S E : Type} (apply : S → E → S) : S → List E → S
  | s, [] => s
  | s, e :: es => applyEffects apply (apply s e) es

@[simp] theorem applyEffects_nil {S E : Type} (apply : S → E → S) (s : S) :
    applyEffects apply s [] = s := rfl

@[simp] theorem applyEffects_cons {S E : Type} (apply : S → E → S) (s : S) (e : E)
    (es : List E) : applyEffects apply s (e :: es) = applyEffects apply (apply s e) es := rfl

theorem applyEffects_append {S E : Type} (apply : S → E → S) (s : S)
    (xs ys : List E) :
    applyEffects apply s (xs ++ ys) =
      applyEffects apply (applyEffects apply s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih => simp [ih]

/-- 一次 pass 的结果：继续（已应用 effects）或把控制权交回调用者。 -/
inductive PassOutcome (S : Type) where
  | continue (s : S)
  | halt (s : S)

/-- `applied` 应用 effects 后继续；`yieldedWith` 保存 effects 后停止。 -/
def runPass {S E : Type} (steps : List (Step S E)) (apply : S → E → S) (s : S) :
    PassOutcome S :=
  match firstApplicable steps s with
  | .notApplicable => .halt s
  | .applied es => .continue (applyEffects apply s es)
  | .yielded => .halt s
  | .yieldedWith es => .halt (applyEffects apply s es)

theorem runPass_nil {S E : Type} (apply : S → E → S) (s : S) :
    runPass ([] : List (Step S E)) apply s = .halt s := rfl

theorem runPass_notApplicable {S E : Type} (st : Step S E) (rest : List (Step S E))
    (apply : S → E → S) (s : S) (h : st.run s = .notApplicable) :
    runPass (st :: rest) apply s = runPass rest apply s := by
  simp [runPass, firstApplicable_notApplicable st rest s h]

theorem runPass_applied {S E : Type} (st : Step S E) (rest : List (Step S E))
    (apply : S → E → S) (s : S) (es : List E) (h : st.run s = .applied es) :
    runPass (st :: rest) apply s = .continue (applyEffects apply s es) := by
  simp [runPass, firstApplicable_applied st rest s es h]

theorem runPass_yielded {S E : Type} (st : Step S E) (rest : List (Step S E))
    (apply : S → E → S) (s : S) (h : st.run s = .yielded) :
    runPass (st :: rest) apply s = .halt s := by
  simp [runPass, firstApplicable_yielded st rest s h]

theorem runPass_yieldedWith {S E : Type} (st : Step S E) (rest : List (Step S E))
    (apply : S → E → S) (s : S) (es : List E)
    (h : st.run s = .yieldedWith es) :
    runPass (st :: rest) apply s = .halt (applyEffects apply s es) := by
  simp [runPass, firstApplicable_yieldedWith st rest s es h]

theorem runPass_all_notApplicable {S E : Type} (steps : List (Step S E))
    (apply : S → E → S) (s : S)
    (h : ∀ st ∈ steps, st.run s = .notApplicable) :
    runPass steps apply s = .halt s := by
  rw [runPass, firstApplicable_all_notApplicable steps s h]

/-! ## 2. permission 模式与优先级 -/

inductive Mode where
  | auto
  | approve
  | smartApprove
  deriving Repr, DecidableEq

inductive Level where
  | alwaysAllow
  | askBefore
  | neverAllow
  deriving Repr, DecidableEq

/-- 检查结果：允许、拒绝、或要求用户确认。 -/
inductive Action where
  | allow
  | deny
  | requireApproval (prompt : Option String)
  deriving Repr, DecidableEq

def Action.executes : Action → Bool
  | .allow => true
  | .deny => false
  | .requireApproval _ => false

/-- 用户 permission 表；查找顺序是 Never > Always > Ask。 -/
structure PermConfig where
  alwaysAllow : List String := []
  askBefore : List String := []
  neverAllow : List String := []

def PermConfig.lookup (c : PermConfig) (tool : String) : Option Level :=
  if tool ∈ c.neverAllow then some .neverAllow
  else if tool ∈ c.alwaysAllow then some .alwaysAllow
  else if tool ∈ c.askBefore then some .askBefore
  else none

theorem lookup_never (c : PermConfig) (tool : String) (h : tool ∈ c.neverAllow) :
    c.lookup tool = some .neverAllow := by
  simp [PermConfig.lookup, h]

theorem lookup_always (c : PermConfig) (tool : String)
    (h : tool ∈ c.alwaysAllow) (hn : tool ∉ c.neverAllow) :
    c.lookup tool = some .alwaysAllow := by
  simp [PermConfig.lookup, h, hn]

theorem lookup_ask (c : PermConfig) (tool : String)
    (h : tool ∈ c.askBefore) (hn : tool ∉ c.neverAllow)
    (ha : tool ∉ c.alwaysAllow) :
    c.lookup tool = some .askBefore := by
  simp [PermConfig.lookup, h, hn, ha]

theorem lookup_none (c : PermConfig) (tool : String)
    (hn : tool ∉ c.neverAllow) (ha : tool ∉ c.alwaysAllow)
    (hq : tool ∉ c.askBefore) :
    c.lookup tool = none := by
  simp [PermConfig.lookup, hn, ha, hq]

/-- Goose 的扩展管理工具；在非 auto 模式下强制询问。 -/
def manageExtensionsTool : String := "extensionmanager__manage_extensions"

def manageExtensionsPrompt : String :=
  "Extension management requires approval for security"

/-- PermissionInspector 的判定。`readOnly` 是工具注解；`llmReadOnly` 是
    SmartApprove 下只读检测的结果。 -/
def inspect (mode : Mode) (user smart : PermConfig)
    (readOnly : Bool) (llmReadOnly : Bool) (tool : String) : Action :=
  match mode with
  | .auto => .allow
  | .approve =>
      match user.lookup tool with
      | some .alwaysAllow => .allow
      | some .neverAllow => .deny
      | some .askBefore => .requireApproval none
      | none => .requireApproval none
  | .smartApprove =>
      match user.lookup tool with
      | some .alwaysAllow => .allow
      | some .neverAllow => .deny
      | some .askBefore => .requireApproval none
      | none =>
          if readOnly then .allow
          else if tool = manageExtensionsTool then
            .requireApproval (some manageExtensionsPrompt)
          else
            match smart.lookup tool with
            | none => if llmReadOnly then .allow else .requireApproval none
            | some .alwaysAllow => if llmReadOnly then .allow else .requireApproval none
            | some .askBefore => .requireApproval none
            | some .neverAllow => .requireApproval none

theorem inspect_auto (user smart : PermConfig) (readOnly llmReadOnly : Bool)
    (tool : String) : inspect .auto user smart readOnly llmReadOnly tool = .allow := rfl

theorem inspect_approve_user_never (user smart : PermConfig) (readOnly llmReadOnly : Bool)
    (tool : String) (h : user.lookup tool = some .neverAllow) :
    inspect .approve user smart readOnly llmReadOnly tool = .deny := by
  simp [inspect, h]

theorem inspect_approve_user_always (user smart : PermConfig) (readOnly llmReadOnly : Bool)
    (tool : String) (h : user.lookup tool = some .alwaysAllow) :
    inspect .approve user smart readOnly llmReadOnly tool = .allow := by
  simp [inspect, h]

theorem inspect_approve_unknown (user smart : PermConfig) (readOnly llmReadOnly : Bool)
    (tool : String) (h : user.lookup tool = none) :
    inspect .approve user smart readOnly llmReadOnly tool = .requireApproval none := by
  simp [inspect, h]

theorem inspect_approve_ignores_readonly (user smart : PermConfig)
    (llmReadOnly : Bool) (tool : String) (h : user.lookup tool = none) :
    inspect .approve user smart true llmReadOnly tool = .requireApproval none := by
  simp [inspect, h]

theorem inspect_smart_user_never (user smart : PermConfig) (readOnly llmReadOnly : Bool)
    (tool : String) (h : user.lookup tool = some .neverAllow) :
    inspect .smartApprove user smart readOnly llmReadOnly tool = .deny := by
  simp [inspect, h]

theorem inspect_smart_user_always (user smart : PermConfig) (readOnly llmReadOnly : Bool)
    (tool : String) (h : user.lookup tool = some .alwaysAllow) :
    inspect .smartApprove user smart readOnly llmReadOnly tool = .allow := by
  simp [inspect, h]

theorem inspect_smart_readonly (user smart : PermConfig) (llmReadOnly : Bool)
    (tool : String) (h : user.lookup tool = none) :
    inspect .smartApprove user smart true llmReadOnly tool = .allow := by
  simp [inspect, h]

theorem inspect_smart_manage_extensions (user smart : PermConfig) (llmReadOnly : Bool)
    (h : user.lookup manageExtensionsTool = none) :
    inspect .smartApprove user smart false llmReadOnly manageExtensionsTool =
      .requireApproval (some manageExtensionsPrompt) := by
  simp [inspect, h]

theorem inspect_smart_unknown (user smart : PermConfig) (tool : String)
    (huser : user.lookup tool = none) (hne : tool ≠ manageExtensionsTool)
    (hsmart : smart.lookup tool = none) :
    inspect .smartApprove user smart false false tool = .requireApproval none := by
  simp [inspect, huser, hne, hsmart]

/-- 非 auto 模式下，用户显式 NeverAllow 总是拒绝。 -/
theorem inspect_never_denies (mode : Mode) (user smart : PermConfig)
    (readOnly llmReadOnly : Bool) (tool : String)
    (hmode : mode ≠ .auto) (h : user.lookup tool = some .neverAllow) :
    inspect mode user smart readOnly llmReadOnly tool = .deny := by
  cases mode with
  | auto => contradiction
  | approve => exact inspect_approve_user_never user smart readOnly llmReadOnly tool h
  | smartApprove => exact inspect_smart_user_never user smart readOnly llmReadOnly tool h

/-! ## 3. approval 决策与执行 -/

inductive Permission where
  | alwaysAllow
  | allowOnce
  | cancel
  | denyOnce
  | alwaysDeny
  deriving Repr, DecidableEq

def Permission.executes : Permission → Bool
  | .alwaysAllow => true
  | .allowOnce => true
  | .cancel => false
  | .denyOnce => false
  | .alwaysDeny => false

theorem allow_permits (p : Permission) (h : p = .alwaysAllow ∨ p = .allowOnce) :
    p.executes = true := by
  rcases h with rfl | rfl <;> rfl

theorem deny_blocks (p : Permission) (h : p = .alwaysDeny ∨ p = .denyOnce ∨ p = .cancel) :
    p.executes = false := by
  rcases h with rfl | rfl | rfl <;> rfl

/-- 在确认阶段，只有 AlwaysAllow/AllowOnce 放行；其余写回错误。 -/
inductive AnswerEffect where
  | seen
  | error
  deriving Repr, DecidableEq

def answerEffect (p : Permission) : AnswerEffect :=
  if p.executes then .seen else .error

theorem deny_answer_error (p : Permission)
    (h : p = .alwaysDeny ∨ p = .denyOnce ∨ p = .cancel) :
    answerEffect p = .error := by
  cases p <;> simp_all [answerEffect, Permission.executes]

theorem allow_answer_seen (p : Permission)
    (h : p = .alwaysAllow ∨ p = .allowOnce) :
    answerEffect p = .seen := by
  cases p <;> simp_all [answerEffect, Permission.executes]

inductive Decision where
  | allow
  | deny (reason : String)
  | ask (prompt : Option String)
  deriving Repr, DecidableEq

def Decision.executes : Decision → Bool
  | .allow => true
  | .deny _ => false
  | .ask _ => false

theorem decision_deny_no_exec (reason : String) :
    (Decision.deny reason).executes = false := rfl

theorem decision_ask_no_exec (prompt : Option String) :
    (Decision.ask prompt).executes = false := rfl

/-- 单个请求的 approval 状态。 -/
structure ApprovalState where
  seen : List String := []
  errors : List String := []
  waiting : List String := []

def ApprovalState.executable (s : ApprovalState) (id : String) : Bool :=
  id ∈ s.seen

def ApprovalState.allow (s : ApprovalState) (id : String) : ApprovalState :=
  { seen := id :: s.seen.filter (fun x => x ≠ id)
    errors := s.errors.filter (fun x => x ≠ id)
    waiting := s.waiting.filter (fun x => x ≠ id) }

def ApprovalState.deny (s : ApprovalState) (id : String) : ApprovalState :=
  { seen := s.seen.filter (fun x => x ≠ id)
    errors := id :: s.errors.filter (fun x => x ≠ id)
    waiting := s.waiting.filter (fun x => x ≠ id) }

def ApprovalState.ask (s : ApprovalState) (id : String) : ApprovalState :=
  if id ∈ s.seen then s
  else { s with waiting := id :: s.waiting.filter (fun x => x ≠ id) }

theorem approval_allow_executable (s : ApprovalState) (id : String) :
    (s.allow id).executable id = true := by
  simp [ApprovalState.executable, ApprovalState.allow]

theorem approval_deny_not_executable (s : ApprovalState) (id : String) :
    (s.deny id).executable id = false := by
  simp [ApprovalState.executable, ApprovalState.deny]

theorem approval_ask_not_executable (s : ApprovalState) (id : String)
    (h : id ∉ s.seen) : (s.ask id).executable id = false := by
  simp [ApprovalState.executable, ApprovalState.ask, h]

theorem approval_ask_waits (s : ApprovalState) (id : String) (h : id ∉ s.seen) :
    id ∈ (s.ask id).waiting := by
  simp [ApprovalState.ask, h]

/-- AlwaysAllow/AlwaysDeny 才写回 permission 表；一次性回答不持久化。 -/
structure PermissionStore where
  user : String → Option Level := fun _ => none
  smart : String → Option Level := fun _ => none

def PermissionStore.confirm (s : PermissionStore) (tool : String)
    (p : Permission) : PermissionStore :=
  match p with
  | .alwaysAllow => { s with user := fun x => if x = tool then some .alwaysAllow else s.user x }
  | .alwaysDeny => { s with user := fun x => if x = tool then some .neverAllow else s.user x }
  | _ => s

theorem confirm_always_allow (s : PermissionStore) (tool : String) :
    (s.confirm tool .alwaysAllow).user tool = some .alwaysAllow := by
  simp [PermissionStore.confirm]

theorem confirm_always_deny (s : PermissionStore) (tool : String) :
    (s.confirm tool .alwaysDeny).user tool = some .neverAllow := by
  simp [PermissionStore.confirm]

theorem confirm_once_unchanged (s : PermissionStore) (tool : String)
    (p : Permission) (h : p = .allowOnce ∨ p = .denyOnce ∨ p = .cancel) :
    s.confirm tool p = s := by
  rcases h with rfl | rfl | rfl <;> rfl

/-! ## 4. extension allowlist -/

structure Extension where
  name : String
  tools : List String
  allowlist : Option (List String) := none

/-- 未设置 allowlist 表示允许 extension 的全部工具；设置后还要在 allowlist 内。 -/
def Extension.allows (e : Extension) (tool : String) : Bool :=
  tool ∈ e.tools &&
    match e.allowlist with
    | none => true
    | some xs => tool ∈ xs

def Extension.call (e : Extension) (tool : String) : Option String :=
  if e.allows tool then some tool else none

theorem extension_not_allowed_no_call (e : Extension) (tool : String)
    (h : e.allows tool = false) : e.call tool = none := by
  simp [Extension.call, h]

theorem extension_no_allowlist_all_tools (e : Extension) (tool : String)
    (h : tool ∈ e.tools) (ha : e.allowlist = none) : e.allows tool = true := by
  simp [Extension.allows, h, ha]

theorem extension_not_in_allowlist_denied (e : Extension) (tool : String)
    (h : tool ∈ e.tools) (xs : List String) (ha : e.allowlist = some xs)
    (hx : tool ∉ xs) : e.allows tool = false := by
  simp [Extension.allows, h, ha, hx]

theorem extension_not_in_tools_denied (e : Extension) (tool : String)
    (h : tool ∉ e.tools) : e.allows tool = false := by
  simp [Extension.allows, h]

/-! ## 5. 子 agent 隔离 -/

inductive SessionType where
  | user
  | subAgent
  deriving Repr, DecidableEq

structure Session where
  id : String
  type : SessionType
  parent : Option String := none

def Session.canDelegate (s : Session) : Prop :=
  s.type = .user

def Session.canStart (parent child : Session) : Prop :=
  child.type = .subAgent ∧ child.parent = some parent.id

theorem subagent_cannot_delegate (s : Session) (h : s.type = .subAgent) :
    ¬ s.canDelegate := by
  intro hc
  simp [Session.canDelegate, h] at hc

theorem foreign_subagent_rejected (parent child : Session)
    (h : child.parent ≠ some parent.id) : ¬ parent.canStart child := by
  intro hc
  exact h hc.2

theorem own_subagent_accepted (parent child : Session)
    (ht : child.type = .subAgent) (hp : child.parent = some parent.id) :
    parent.canStart child :=
  ⟨ht, hp⟩

end Goose
