/-!
# OpenAI Codex 的设计思想：一个可机器检查的形式化

Codex 与 FreeHand / Pi / DeepSeek Harness 的关键差别是 **policy-enforced execution**：
模型提出命令或补丁，harness 在执行前用 execpolicy、sandbox、approval 三层策略裁决；
拒绝是吸收态，approval 不能绕过 sandbox，`never` 不能把 prompt 变成执行。

本文件形式化五组主张：

1. **决策格**：execpolicy 的 `Allow < Prompt < PromptUser < Forbidden` 取最大值；
   复合命令里任一子命令 `Forbidden` 则整体 `Forbidden`（deny-wins）。
2. **approval 门控**：`Never` 拒绝一切 prompt；`UnlessTrusted` 对未匹配命令一律提示；
   `Granular` 分别控制 rule prompt 与 sandbox-approval prompt。
3. **危险命令**：在 `Never` 下直接 `Forbidden`；其余策略下至少 `Prompt`，绝不静默 `Allow`。
4. **sandbox**：`read-only` 永不允许写；`workspace-write` 只允许写 writable roots 内、
   且不在 read-only subpath 下的路径；`danger-full-access` 全允许；网络开关独立。
5. **apply_patch 安全**：空补丁直接拒绝；`UnlessTrusted` 非空即询问；
   约束在可写路径内且有 sandbox 时自动批准；`Never` 对越界补丁直接拒绝。
   末尾附带 AGENTS.md 的 override 优先、未信任不加载、预算截断。

此外 `guard` 把 execpolicy、approval 与 sandbox 组合成单一 `Safety` 判定：
forbidden 永不执行，prompt 需 approval 允许，sandbox 拒绝写直接拒绝。

不形式化：Rust 运行时、实际 syscall/sandbox 后端、网络代理实现、rollout 持久化、
模型流式协议、MCP 与 skill 生态。这里证明的是策略层的判定不变量。
-/

namespace Codex

/-! ## 1. Execpolicy 决策格 -/

inductive Decision where
  | allow
  | prompt
  | promptUser
  | forbidden
  deriving Repr, DecidableEq

/-- 声明顺序就是优先级：allow < prompt < promptUser < forbidden。 -/
def Decision.rank : Decision → Nat
  | .allow => 0
  | .prompt => 1
  | .promptUser => 2
  | .forbidden => 3

@[simp] theorem rank_le_three (d : Decision) : d.rank ≤ 3 := by
  cases d <;> simp [Decision.rank]

/-- 两条规则的聚合：取更严格者。 -/
def maxD (a b : Decision) : Decision :=
  if a.rank ≤ b.rank then b else a

@[simp] theorem maxD_forbidden_left (d : Decision) : maxD .forbidden d = .forbidden := by
  cases d <;> simp [maxD, Decision.rank]

@[simp] theorem maxD_forbidden_right (d : Decision) : maxD d .forbidden = .forbidden := by
  cases d <;> simp [maxD, Decision.rank]

/-- 一组匹配规则的整体判定；空集合无判定。 -/
def eval : List Decision → Option Decision
  | [] => none
  | d :: ds => some (ds.foldl maxD d)

@[simp] theorem eval_nil : eval [] = none := rfl

@[simp] theorem eval_cons (d : Decision) (ds : List Decision) :
    eval (d :: ds) = some (ds.foldl maxD d) := rfl

theorem foldl_forbidden (ds : List Decision) :
    ds.foldl maxD Decision.forbidden = Decision.forbidden := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
      simp [List.foldl_cons, maxD_forbidden_left, ih]

theorem foldl_of_mem_forbidden : ∀ {ds : List Decision} (init : Decision),
    Decision.forbidden ∈ ds → ds.foldl maxD init = Decision.forbidden
  | [], _, h => by simp at h
  | d :: ds, init, h => by
      rw [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | h'
      · simp [maxD_forbidden_right, foldl_forbidden]
      · exact foldl_of_mem_forbidden (ds := ds) (maxD init d) h'

/-- 任一匹配为 `forbidden`，整体就是 `forbidden`。 -/
theorem eval_forbidden {ds : List Decision} (h : Decision.forbidden ∈ ds) :
    eval ds = some .forbidden := by
  cases ds with
  | nil => simp at h
  | cons d ds =>
      rcases List.mem_cons.mp h with rfl | hds
      · simp [eval, foldl_forbidden]
      · exact congrArg some (foldl_of_mem_forbidden (ds := ds) d hds)

theorem foldl_allow_of_all_allow : ∀ {ds : List Decision},
    (∀ d ∈ ds, d = .allow) → ds.foldl maxD Decision.allow = Decision.allow
  | [], _ => rfl
  | d :: ds, h => by
      have hd : d = .allow := h d (by simp)
      subst hd
      have hds : ∀ x ∈ ds, x = .allow := fun x hx => h x (by simp [hx])
      simp [List.foldl_cons, maxD, Decision.rank, foldl_allow_of_all_allow hds]

/-- 全部为 `allow` 时整体才 `allow`。 -/
theorem eval_all_allow {ds : List Decision} (hne : ds ≠ [])
    (h : ∀ d ∈ ds, d = .allow) : eval ds = some .allow := by
  cases ds with
  | nil => exact absurd rfl hne
  | cons d ds =>
      have hd : d = .allow := h d (by simp)
      subst hd
      have hds : ∀ x ∈ ds, x = .allow := fun x hx => h x (by simp [hx])
      simp [eval, foldl_allow_of_all_allow hds]

/-- 复合命令的判定 = 所有子命令匹配规则的并集再取最大。 -/
def evalCommands (cmds : List (List Decision)) : Option Decision :=
  eval cmds.flatten

/-- 复合命令中任一子命令含 `forbidden`，整体 `forbidden`。 -/
theorem compound_forbidden (cmds : List (List Decision))
    (h : ∃ c ∈ cmds, Decision.forbidden ∈ c) :
    evalCommands cmds = some .forbidden := by
  obtain ⟨c, hc, hf⟩ := h
  unfold evalCommands
  exact eval_forbidden (List.mem_flatten.mpr ⟨c, hc, hf⟩)

/-! ## 2. Approval 门控 -/

inductive AskForApproval where
  | unlessTrusted
  | onRequest
  | granular (rules : Bool) (sandboxApproval : Bool)
  | never
  deriving Repr, DecidableEq

/-- `prompt_is_rejected_by_policy`：这个 prompt 是否允许展示给用户。 -/
def promptAllowed : AskForApproval → Bool → Bool
  | .never, _ => false
  | .onRequest, _ => true
  | .unlessTrusted, _ => true
  | .granular rules sandbox, isRule => if isRule then rules else sandbox

@[simp] theorem never_rejects_prompt (isRule : Bool) :
    promptAllowed .never isRule = false := rfl

@[simp] theorem on_request_allows_prompt (isRule : Bool) :
    promptAllowed .onRequest isRule = true := rfl

@[simp] theorem untrusted_allows_prompt (isRule : Bool) :
    promptAllowed .unlessTrusted isRule = true := rfl

theorem granular_rule_flag (sandbox : Bool) :
    promptAllowed (.granular true sandbox) true = true := rfl

theorem granular_sandbox_flag (rules : Bool) :
    promptAllowed (.granular rules true) false = true := rfl

/-- 未匹配命令的默认判定（无危险标记、无 sandbox override）。 -/
def unmatchedDecision (p : AskForApproval) (restricted override : Bool) : Decision :=
  match p with
  | .never => .allow
  | .unlessTrusted => .prompt
  | .onRequest => if restricted && override then .prompt else .allow
  | .granular _ _ => if restricted && override then .prompt else .allow

theorem never_unmatched_allows (restricted override : Bool) :
    unmatchedDecision .never restricted override = .allow := rfl

theorem untrusted_unmatched_prompts (restricted override : Bool) :
    unmatchedDecision .unlessTrusted restricted override = .prompt := rfl

theorem restricted_override_prompts (p : AskForApproval) (h : p = .onRequest ∨ ∃ r s, p = .granular r s) :
    unmatchedDecision p true true = .prompt := by
  rcases h with rfl | ⟨r, s, rfl⟩ <;> rfl

/-- 危险命令：`Never` 下直接禁止，其余策略至少提示。 -/
def dangerousDecision : AskForApproval → Decision
  | .never => .forbidden
  | _ => .prompt

theorem dangerous_never_forbidden : dangerousDecision .never = .forbidden := rfl

theorem dangerous_not_never_prompts (p : AskForApproval) (h : p ≠ .never) :
    dangerousDecision p = .prompt := by
  cases p <;> simp_all [dangerousDecision]

/-- 危险命令在任何策略下都不会被静默 `allow`。 -/
theorem dangerous_never_allow (p : AskForApproval) :
    dangerousDecision p ≠ .allow := by
  cases p <;> simp [dangerousDecision]

/-! ## 3. Sandbox：文件与网络 -/

abbrev Path := List Nat

def isPrefix : Path → Path → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a = b) && isPrefix as bs

@[simp] theorem isPrefix_nil (p : Path) : isPrefix [] p = true := rfl

@[simp] theorem isPrefix_self (p : Path) : isPrefix p p = true := by
  induction p with
  | nil => rfl
  | cons a as ih => simp [isPrefix, ih]

theorem isPrefix_trans {a b c : Path}
    (hab : isPrefix a b = true) (hbc : isPrefix b c = true) :
    isPrefix a c = true := by
  induction a generalizing b c with
  | nil => rfl
  | cons x xs ih =>
      cases b with
      | nil => simp [isPrefix] at hab
      | cons y ys =>
          cases c with
          | nil => simp [isPrefix] at hbc
          | cons z zs =>
              simp [isPrefix] at hab hbc ⊢
              exact ⟨hab.1.trans hbc.1, ih hab.2 hbc.2⟩

/-- 某个 read-only subpath 是否覆盖该路径。 -/
def anyPrefix : List Path → Path → Bool
  | [], _ => false
  | s :: ss, p => isPrefix s p || anyPrefix ss p

theorem anyPrefix_witness {subs : List Path} {p : Path}
    (h : anyPrefix subs p = true) : ∃ s ∈ subs, isPrefix s p = true := by
  induction subs with
  | nil => simp [anyPrefix] at h
  | cons s ss ih =>
      simp [anyPrefix] at h
      rcases h with hs | hs
      · exact ⟨s, by simp, hs⟩
      · obtain ⟨t, ht, htp⟩ := ih hs
        exact ⟨t, by simp [ht], htp⟩

/-- 一个可写根及其 read-only carveout。 -/
structure WritableRoot where
  root : Path
  readOnlySubpaths : List Path
  deriving Repr

def WritableRoot.allows (w : WritableRoot) (p : Path) : Bool :=
  isPrefix w.root p && !anyPrefix w.readOnlySubpaths p

theorem allows_requires_root {w : WritableRoot} {p : Path}
    (h : w.allows p = true) : isPrefix w.root p = true := by
  have hh : isPrefix w.root p = true ∧ (!anyPrefix w.readOnlySubpaths p) = true := by
    simpa [WritableRoot.allows] using h
  exact hh.1

theorem read_only_subpath_denied {w : WritableRoot} {p : Path}
    (h : anyPrefix w.readOnlySubpaths p = true) : w.allows p = false := by
  simp [WritableRoot.allows, h]

inductive SandboxPolicy where
  | dangerFullAccess
  | readOnly (networkAccess : Bool)
  | workspaceWrite (roots : List WritableRoot) (networkAccess : Bool)
  deriving Repr

def anyAllows : List WritableRoot → Path → Bool
  | [], _ => false
  | r :: rs, p => r.allows p || anyAllows rs p

theorem anyAllows_witness {roots : List WritableRoot} {p : Path}
    (h : anyAllows roots p = true) : ∃ w ∈ roots, w.allows p = true := by
  induction roots with
  | nil => simp [anyAllows] at h
  | cons r rs ih =>
      simp [anyAllows] at h
      rcases h with hr | hr
      · exact ⟨r, by simp, hr⟩
      · obtain ⟨w, hw, hwp⟩ := ih hr
        exact ⟨w, by simp [hw], hwp⟩

def canWrite : SandboxPolicy → Path → Bool
  | .dangerFullAccess, _ => true
  | .readOnly _, _ => false
  | .workspaceWrite roots _, p => anyAllows roots p

theorem full_access_allows_write (p : Path) :
    canWrite .dangerFullAccess p = true := rfl

theorem read_only_denies_write (network : Bool) (p : Path) :
    canWrite (.readOnly network) p = false := rfl

/-- workspace-write 的任何可写路径都必须落在某个 writable root 内。 -/
theorem workspace_write_requires_root {roots : List WritableRoot} {network : Bool} {p : Path}
    (h : canWrite (.workspaceWrite roots network) p = true) :
    ∃ w ∈ roots, isPrefix w.root p = true := by
  obtain ⟨w, hw, hwp⟩ := anyAllows_witness h
  exact ⟨w, hw, allows_requires_root hwp⟩

theorem workspace_write_subset_full {roots : List WritableRoot} {network : Bool} {p : Path}
    (_h : canWrite (.workspaceWrite roots network) p = true) :
    canWrite .dangerFullAccess p = true := rfl

def networkAllowed : SandboxPolicy → Bool
  | .dangerFullAccess => true
  | .readOnly n => n
  | .workspaceWrite _ n => n

theorem read_only_network_off : networkAllowed (.readOnly false) = false := rfl

theorem workspace_network_off (roots : List WritableRoot) :
    networkAllowed (.workspaceWrite roots false) = false := rfl

/-! ## 4. apply_patch 安全判定 -/

inductive Safety where
  | autoApprove
  | askUser
  | reject (reason : String)
  deriving Repr, DecidableEq

def rejectsSandboxApproval : AskForApproval → Bool
  | .never => true
  | .granular _ sandbox => !sandbox
  | _ => false

/-- `assess_patch_safety` 的抽象：空补丁先拒绝；`UnlessTrusted` 先询问；
    约束在可写路径且有 sandbox 时自动批准；否则按策略拒绝或询问。 -/
def assessPatch (empty constrained sandboxAvailable outerSandbox : Bool)
    (p : AskForApproval) : Safety :=
  if empty then .reject "empty patch"
  else match p with
    | .unlessTrusted => .askUser
    | _ =>
        if constrained && (outerSandbox || sandboxAvailable) then .autoApprove
        else if rejectsSandboxApproval p then .reject "outside project"
        else .askUser

theorem empty_patch_rejected (constrained sandboxAvailable outerSandbox : Bool)
    (p : AskForApproval) :
    assessPatch true constrained sandboxAvailable outerSandbox p = .reject "empty patch" := rfl

theorem unless_trusted_asks (constrained sandboxAvailable outerSandbox : Bool)
    (h : empty = false) :
    assessPatch empty constrained sandboxAvailable outerSandbox .unlessTrusted = .askUser := by
  subst empty
  simp [assessPatch]

theorem constrained_sandboxed_auto (empty constrained sandboxAvailable outerSandbox : Bool)
    (p : AskForApproval)
    (he : empty = false) (hc : constrained = true)
    (hs : (outerSandbox || sandboxAvailable) = true) (hp : p ≠ .unlessTrusted) :
    assessPatch empty constrained sandboxAvailable outerSandbox p = .autoApprove := by
  subst empty
  subst constrained
  cases p with
  | unlessTrusted => exact (hp rfl).elim
  | onRequest => simp [assessPatch, hs]
  | granular r s => simp [assessPatch, hs]
  | never => simp [assessPatch, hs]

/-- `Never` 永远不会询问：要么自动批准，要么直接拒绝。 -/
theorem never_never_asks (empty constrained sandboxAvailable outerSandbox : Bool) :
    assessPatch empty constrained sandboxAvailable outerSandbox .never ≠ .askUser := by
  cases empty with
  | true => simp [assessPatch]
  | false =>
      cases constrained with
      | true =>
          cases h : (outerSandbox || sandboxAvailable) with
          | true => simp [assessPatch, h]
          | false => simp [assessPatch, h, rejectsSandboxApproval]
      | false => simp [assessPatch, rejectsSandboxApproval]

theorem never_unconstrained_rejects (sandboxAvailable outerSandbox : Bool)
    (h : empty = false) :
    assessPatch empty false sandboxAvailable outerSandbox .never = .reject "outside project" := by
  subst empty
  simp [assessPatch, rejectsSandboxApproval]

theorem granular_no_sandbox_rejects (empty sandboxAvailable outerSandbox : Bool)
    (rules : Bool) (h : empty = false) :
    assessPatch empty false sandboxAvailable outerSandbox (.granular rules false) =
      .reject "outside project" := by
  subst empty
  simp [assessPatch, rejectsSandboxApproval]

/-! ## 5. 组合 guard：execpolicy + approval + sandbox -/

/-- 模型提交的一条命令（token 序列）。 -/
abbrev Command := List String

/-- `guard` 的输入：execpolicy 匹配结果、approval 策略、sandbox 与写入目标。 -/
structure Request where
  policy : List (List Decision) := []
  approval : AskForApproval := .unlessTrusted
  sandbox : SandboxPolicy := .readOnly false
  write : Option Path := none
  dangerous : Bool := false
  restricted : Bool := false
  override : Bool := false
  deriving Repr

/-- 无 broker 时的执行语义：只有 autoApprove 执行；ask/reject 都不执行。 -/
def Safety.executes : Safety → Bool
  | .autoApprove => true
  | .askUser => false
  | .reject _ => false

/-- execpolicy 与 approval 的默认判定：危险命令先按 `dangerousDecision`；
    否则命中规则用规则判定，未命中用 `unmatchedDecision`。 -/
def policyDecision (r : Request) : Decision :=
  if r.dangerous then dangerousDecision r.approval
  else match evalCommands r.policy with
    | some d => d
    | none => unmatchedDecision r.approval r.restricted r.override

/-- approval 门控：prompt 由 `promptAllowed` 决定是否展示，否则拒绝。 -/
def policySafety (r : Request) : Safety :=
  match policyDecision r with
  | .allow => .autoApprove
  | .prompt =>
      if promptAllowed r.approval true then .askUser else .reject "prompt suppressed"
  | .promptUser =>
      if promptAllowed r.approval false then .askUser else .reject "prompt suppressed"
  | .forbidden => .reject "execpolicy forbids"

/-- 三层组合：sandbox 拒绝写立即拒绝；否则回到 execpolicy/approval 门控。 -/
def guard (r : Request) : Safety :=
  match r.write with
  | none => policySafety r
  | some p =>
      if canWrite r.sandbox p then policySafety r else .reject "sandbox denies write"

/-- 未命中任何 execpolicy 规则时，`policyDecision` 恰为 `unmatchedDecision`。 -/
theorem policyDecision_unmatched (r : Request)
    (hp : evalCommands r.policy = none) (hd : r.dangerous = false) :
    policyDecision r = unmatchedDecision r.approval r.restricted r.override := by
  simp [policyDecision, hp, hd]

/-- `Never` + 未命中 + 无危险标记：不询问，按 approval 默认直接 allow。 -/
theorem guard_never_unmatched_allows (r : Request)
    (hp : evalCommands r.policy = none) (hd : r.dangerous = false)
    (ha : r.approval = .never) (hw : r.write = none) :
    guard r = .autoApprove := by
  have hpd : policyDecision r = .allow := by
    rw [policyDecision_unmatched r hp hd, ha]
    rfl
  simp [guard, hw, policySafety, hpd]

/-- forbidden 的判定无论如何都不会自动执行。 -/
theorem guard_forbidden_never_executes (r : Request)
    (h : policyDecision r = .forbidden) :
    (guard r).executes = false := by
  cases hw : r.write with
  | none => simp [guard, hw, policySafety, h, Safety.executes]
  | some p =>
      cases hc : canWrite r.sandbox p with
      | true => simp [guard, hw, hc, policySafety, h, Safety.executes]
      | false => simp [guard, hw, hc, Safety.executes]

/-- prompt 被 approval 策略允许时，guard 给出 ask。 -/
theorem guard_prompt_allowed_asks (r : Request)
    (h : policyDecision r = .prompt)
    (ha : promptAllowed r.approval true = true) (hw : r.write = none) :
    guard r = .askUser := by
  simp [guard, hw, policySafety, h, ha]

/-- prompt 被 approval 策略压制时，guard 直接拒绝而不是静默执行。 -/
theorem guard_prompt_suppressed_rejects (r : Request)
    (h : policyDecision r = .prompt)
    (ha : promptAllowed r.approval true = false) (hw : r.write = none) :
    guard r = .reject "prompt suppressed" := by
  simp [guard, hw, policySafety, h, ha]

/-- `Never` 下的 prompt 一律拒绝。 -/
theorem guard_never_prompt_rejected (r : Request)
    (h : policyDecision r = .prompt) (ha : r.approval = .never) (hw : r.write = none) :
    guard r = .reject "prompt suppressed" :=
  guard_prompt_suppressed_rejects r h (by simp [ha]) hw

/-- sandbox 拒绝写入时 guard 直接拒绝。 -/
theorem guard_sandbox_denies_write (r : Request) (p : Path)
    (hw : r.write = some p) (hc : canWrite r.sandbox p = false) :
    guard r = .reject "sandbox denies write" := by
  simp [guard, hw, hc]

/-- sandbox 拒绝写入的请求永不执行。 -/
theorem guard_sandbox_write_never_executes (r : Request) (p : Path)
    (hw : r.write = some p) (hc : canWrite r.sandbox p = false) :
    (guard r).executes = false := by
  simp [guard_sandbox_denies_write r p hw hc, Safety.executes]

/-- 危险命令在 `Never` 下被 guard 直接拒绝。 -/
theorem guard_never_dangerous_rejects (r : Request)
    (hd : r.dangerous = true) (ha : r.approval = .never) (hw : r.write = none) :
    guard r = .reject "execpolicy forbids" := by
  have hpd : policyDecision r = .forbidden := by
    simp [policyDecision, hd, ha, dangerousDecision]
  simp [guard, hw, policySafety, hpd]

/-! ## 6. AGENTS.md：override、信任、预算 -/

/-- 同一目录内 `AGENTS.override.md` 优先于 `AGENTS.md`。 -/
def selectDoc (override present : Bool) : Option String :=
  if override then some "AGENTS.override.md"
  else if present then some "AGENTS.md"
  else none

theorem override_preferred (present : Bool) :
    selectDoc true present = some "AGENTS.override.md" := rfl

theorem fallback_agents (present : Bool) :
    selectDoc false present = if present then some "AGENTS.md" else none := rfl

def loadProject (trusted override present : Bool) : Option String :=
  if trusted then selectDoc override present else none

theorem untrusted_no_project (override present : Bool) :
    loadProject false override present = none := rfl

theorem trusted_uses_override (present : Bool) :
    loadProject true true present = some "AGENTS.override.md" := rfl

/-- 文件内容抽象为 token 序列；预算按字节（这里按 token）截断。 -/
structure Doc where
  content : List Nat
  deriving Repr

def Doc.bytes (d : Doc) : Nat := d.content.length

def truncate (remaining : Nat) (d : Doc) : Doc :=
  { content := d.content.take remaining }

def totalBytes (ds : List Doc) : Nat := (ds.map Doc.bytes).sum

def assemble : Nat → List Doc → List Doc
  | _, [] => []
  | 0, _ => []
  | budget + 1, d :: ds =>
      let d' := truncate (budget + 1) d
      d' :: assemble (budget + 1 - d'.bytes) ds

theorem assemble_zero (ds : List Doc) : assemble 0 ds = [] := by
  cases ds <;> rfl

theorem truncate_bytes_le (remaining : Nat) (d : Doc) :
    (truncate remaining d).bytes ≤ remaining := by
  simp [truncate, Doc.bytes]
  exact Nat.min_le_left _ _

theorem truncate_prefix (remaining : Nat) (d : Doc) :
    (truncate remaining d).content <+: d.content := by
  simpa [truncate] using List.take_prefix remaining d.content

theorem Doc.bytes_le_total {d : Doc} {ds : List Doc} (h : d ∈ ds) :
    d.bytes ≤ totalBytes ds := by
  induction ds with
  | nil => simp at h
  | cons x xs ih =>
      rcases List.mem_cons.mp h with rfl | h'
      · simp [totalBytes, Doc.bytes]
      · have hx := ih h'
        simp [totalBytes, Doc.bytes] at hx ⊢
        omega

theorem assemble_total_le (budget : Nat) (ds : List Doc) :
    totalBytes (assemble budget ds) ≤ budget := by
  induction ds generalizing budget with
  | nil => simp [assemble, totalBytes]
  | cons d ds ih =>
      cases budget with
      | zero => simp [assemble, totalBytes]
      | succ b =>
          have hd : (truncate (b + 1) d).bytes ≤ b + 1 := truncate_bytes_le (b + 1) d
          have hrest : (List.map Doc.bytes
              (assemble (b + 1 - (truncate (b + 1) d).bytes) ds)).sum ≤
              b + 1 - (truncate (b + 1) d).bytes := by
            simpa [totalBytes] using ih (b + 1 - (truncate (b + 1) d).bytes)
          simp [assemble, totalBytes]
          omega

/-! ## 7. 汇总 -/

/-- Codex 的策略层不变量可以同时成立。 -/
theorem codex_invariants
    (cmds : List (List Decision))
    (hforbid : ∃ c ∈ cmds, Decision.forbidden ∈ c)
    (isRule : Bool)
    (p : AskForApproval) (hnotNever : p ≠ .never)
    (roots : List WritableRoot) (network : Bool) (path : Path)
    (hwrite : canWrite (.workspaceWrite roots network) path = true)
    (constrained sandboxAvailable outerSandbox : Bool)
    (empty : Bool) (he : empty = false)
    (docs : List Doc) (budget : Nat)
    (r : Request) (hforbidGuard : policyDecision r = .forbidden) :
    evalCommands cmds = some .forbidden ∧
    promptAllowed .never isRule = false ∧
    dangerousDecision p = .prompt ∧
    (∃ w ∈ roots, isPrefix w.root path = true) ∧
    assessPatch empty constrained sandboxAvailable outerSandbox .never ≠ .askUser ∧
    assessPatch empty constrained sandboxAvailable outerSandbox .unlessTrusted = .askUser ∧
    (∀ d ∈ assemble budget docs, d.bytes ≤ budget) ∧
    totalBytes (assemble budget docs) ≤ budget ∧
    (guard r).executes = false := by
  refine ⟨compound_forbidden cmds hforbid,
          never_rejects_prompt isRule,
          dangerous_not_never_prompts p hnotNever,
          workspace_write_requires_root hwrite,
          never_never_asks empty constrained sandboxAvailable outerSandbox,
          unless_trusted_asks constrained sandboxAvailable outerSandbox he,
          ?_,
          assemble_total_le budget docs,
          guard_forbidden_never_executes r hforbidGuard⟩
  intro d hd
  exact Nat.le_trans (Doc.bytes_le_total hd) (assemble_total_le budget docs)

end Codex
