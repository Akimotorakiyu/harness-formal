/-!
# ZCode 的设计思想：一个可机器检查的形式化

ZCode 的核心是 **workbench + permission broker + AST-aware Bash policy**：
权限判断不是对整条 shell 字符串做一次 allow/deny，而是先解析 AST、提取「需要审批的
invocation」，再按规则集做 per-invocation 求值；`ask` 进入 broker 异步协商，
没有客户端时 fail closed。plan mode 只在原模式之上收紧权限。

本文件形式化五组主张：

1. **per-invocation 规则求值**：deny 任一 invocation 命中即 deny；否则 ask 任一命中即 ask；
   只有全部 required invocation 被 allow 覆盖才 allow；否则 ask。
2. **compound 安全**：`npm run:*` 不能覆盖 `rm -rf ...`；少一条 allow 仍要询问。
3. **AST fallback**：AST 不安全时 prefix 规则不参与放行，只有完整 exact 能命中；
   fallback 把整条命令当成一个 invocation。
4. **broker fail-closed**：同步 deny 永不执行；`ask` 没有 broker 时拒绝；
   broker 的 deny/escalate 不执行；modify 用替换输入执行。
5. **plan mode 单调性**：plan 允许的工具集合是任何原模式允许集合的子集；
   进入 plan 只收紧；批准退出恢复 pre-plan mode，拒绝保持 plan。

不形式化：真实 `unbash` AST、shell 语义、Fig registry、SQLite 持久化、
TUI/协议、动态 workflow、子 agent mailbox。这里证明的是权限与 mode 层的判定不变量。
-/

namespace ZCode

/-! ## 1. Invocation、规则与匹配 -/

abbrev Token := String
abbrev Invocation := List Token

/-- token 级前缀匹配。 -/
def isPrefix : Invocation → Invocation → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a = b) && isPrefix as bs

@[simp] theorem isPrefix_nil (inv : Invocation) : isPrefix [] inv = true := rfl

@[simp] theorem isPrefix_self (inv : Invocation) : isPrefix inv inv = true := by
  induction inv with
  | nil => rfl
  | cons a as ih => simp [isPrefix, ih]

/-- 规则类型：完整 raw exact，或稳定 prefix。 -/
inductive RuleKind where
  | exact
  | prefix
  deriving Repr, DecidableEq

structure Rule where
  kind : RuleKind
  pattern : Invocation
  deriving Repr, DecidableEq

/-- AST 不安全时 prefix 规则被禁用；exact 仍可命中完整 raw 命令。 -/
def Rule.covers (r : Rule) (astSafe : Bool) (inv : Invocation) : Bool :=
  match r.kind with
  | .exact => decide (r.pattern = inv)
  | .prefix => astSafe && isPrefix r.pattern inv

theorem unsafe_prefix_never_covers (r : Rule) (inv : Invocation)
    (h : r.kind = .prefix) : r.covers false inv = false := by
  cases r with
  | mk kind pattern =>
      cases kind with
      | exact => simp at h
      | «prefix» => simp [Rule.covers]

theorem unsafe_exact_covers (p inv : Invocation) (h : p = inv) :
    Rule.covers { kind := .exact, pattern := p } false inv = true := by
  subst h
  simp [Rule.covers]

theorem unsafe_exact_ne (p inv : Invocation) (h : p ≠ inv) :
    Rule.covers { kind := .exact, pattern := p } false inv = false := by
  simp [Rule.covers, h]

/-! ## 2. Compound command 的 per-invocation 求值 -/

structure Rules where
  deny : List Rule := []
  ask : List Rule := []
  allow : List Rule := []
  deriving Repr

def coveredBy (rules : List Rule) (astSafe : Bool) (inv : Invocation) : Bool :=
  rules.any (fun r => r.covers astSafe inv)

inductive Outcome where
  | allow
  | ask
  | deny
  deriving Repr, DecidableEq

/-- 规则集求值：deny 任一 → deny；否则 ask 任一 → ask；
    全部 required invocation 被 allow 覆盖 → allow；否则 ask。 -/
def evaluate (rules : Rules) (astSafe : Bool) (invs : List Invocation) : Outcome :=
  if invs.any (coveredBy rules.deny astSafe) then .deny
  else if invs.any (coveredBy rules.ask astSafe) then .ask
  else if invs.all (coveredBy rules.allow astSafe) then .allow
  else .ask

/-- 任一 required invocation 命中 deny 规则，整体 deny。 -/
theorem deny_if_any (rules : Rules) (astSafe : Bool) (invs : List Invocation)
    (h : invs.any (coveredBy rules.deny astSafe) = true) :
    evaluate rules astSafe invs = .deny := by
  simp [evaluate, h]

/-- 没有 deny、但任一 invocation 命中 ask，整体 ask。 -/
theorem ask_if_any (rules : Rules) (astSafe : Bool) (invs : List Invocation)
    (hd : invs.any (coveredBy rules.deny astSafe) = false)
    (ha : invs.any (coveredBy rules.ask astSafe) = true) :
    evaluate rules astSafe invs = .ask := by
  simp [evaluate, hd, ha]

/-- allow 是强条件：所有 required invocation 都必须被 allow 覆盖。 -/
theorem allow_requires_all (rules : Rules) (astSafe : Bool) (invs : List Invocation)
    (h : evaluate rules astSafe invs = .allow) :
    invs.all (coveredBy rules.allow astSafe) = true := by
  unfold evaluate at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · assumption
      · simp at h

/-- 只要有一个 required invocation 没被 allow 覆盖，结果就不是 allow。 -/
theorem partial_allow_not_allow (rules : Rules) (astSafe : Bool) (invs : List Invocation)
    (hd : invs.any (coveredBy rules.deny astSafe) = false)
    (ha : invs.any (coveredBy rules.ask astSafe) = false)
    (h : invs.all (coveredBy rules.allow astSafe) = false) :
    evaluate rules astSafe invs = .ask := by
  simp [evaluate, hd, ha, h]

/-- `npm run:*` 不能覆盖 `rm -rf ...`。 -/
theorem compound_prefix_not_swallow :
    Rule.covers { kind := .prefix, pattern := ["npm", "run"] } true
      ["rm", "-rf", "build"] = false := by
  decide

/-- 只允许 `npm run:*` 时，带追加删除命令的 compound 仍然 ask。 -/
theorem compound_partial_still_asks :
    evaluate
      { deny := [], ask := [],
        allow := [{ kind := .prefix, pattern := ["npm", "run"] }] }
      true
      [["npm", "run", "test"], ["rm", "-rf", "build"]] = .ask := by
  decide

/-- 两条 allow 规则覆盖全部 invocation 时才 allow。 -/
theorem compound_all_covered_allows :
    evaluate
      { deny := [], ask := [],
        allow := [{ kind := .prefix, pattern := ["npm", "run"] },
                  { kind := .exact, pattern := ["rm", "-rf", "build"] }] }
      true
      [["npm", "run", "test"], ["rm", "-rf", "build"]] = .allow := by
  decide

/-! ## 3. AST 安全与 fallback -/

structure StrictPlan where
  astSafe : Bool
  required : List Invocation
  raw : Invocation
  deriving Repr

/-- AST 不安全时，整条 raw 命令作为唯一 invocation；prefix 不参与放行。 -/
def makePlan (astSafe : Bool) (required : List Invocation) (raw : Invocation) : StrictPlan :=
  if astSafe then { astSafe, required, raw }
  else { astSafe, required := [raw], raw }

theorem unsafe_plan_single_invocation (required : List Invocation) (raw : Invocation) :
    (makePlan false required raw).required = [raw] := rfl

theorem unsafe_plan_prefix_disabled (required : List Invocation) (raw : Invocation)
    (r : Rule) (h : r.kind = .prefix) :
    r.covers (makePlan false required raw).astSafe raw = false := by
  simpa [makePlan] using unsafe_prefix_never_covers r raw h

theorem unsafe_plan_exact_can_cover (required : List Invocation) (raw : Invocation) :
    Rule.covers { kind := .exact, pattern := raw } (makePlan false required raw).astSafe raw = true := by
  simp [Rule.covers]

/-- AST 安全时保留全部 required invocation。 -/
theorem safe_plan_keeps_required (required : List Invocation) (raw : Invocation) :
    (makePlan true required raw).required = required := rfl

/-! ## 4. Permission broker：fail-closed 与执行门控 -/

inductive Check where
  | allow
  | ask
  | deny
  deriving Repr, DecidableEq

inductive BrokerDecision where
  | allow
  | modify (input : Invocation)
  | deny
  | escalate
  deriving Repr, DecidableEq

structure Execution where
  executed : Bool
  input : Invocation
  deriving Repr

/-- 同步策略 + 可选 broker 的最终执行。 -/
def runTool (check : Check) (broker : Option BrokerDecision)
    (original : Invocation) : Execution :=
  match check with
  | .allow => { executed := true, input := original }
  | .deny => { executed := false, input := original }
  | .ask =>
      match broker with
      | none => { executed := false, input := original }
      | some .allow => { executed := true, input := original }
      | some (.modify newInput) => { executed := true, input := newInput }
      | some .deny => { executed := false, input := original }
      | some .escalate => { executed := false, input := original }

/-- 求值结果到同步 `Check` 的桥：deny→deny，ask→ask，allow→allow。 -/
def outcomeToCheck : Outcome → Check
  | .allow => .allow
  | .ask => .ask
  | .deny => .deny

@[simp] theorem outcomeToCheck_allow : outcomeToCheck .allow = .allow := rfl
@[simp] theorem outcomeToCheck_ask : outcomeToCheck .ask = .ask := rfl
@[simp] theorem outcomeToCheck_deny : outcomeToCheck .deny = .deny := rfl

/-- 用 `StrictPlan` 的 `astSafe` 与 `required` 求值；`required` 是唯一输入。 -/
def evaluatePlan (rules : Rules) (plan : StrictPlan) : Outcome :=
  evaluate rules plan.astSafe plan.required

/-- plan 求值结果映射到执行前的同步 check。 -/
def planCheck (rules : Rules) (plan : StrictPlan) : Check :=
  outcomeToCheck (evaluatePlan rules plan)

/-- 求值、映射、执行：`plan` 的 required 判定配上原始 `raw` 命令。 -/
def runPlan (rules : Rules) (plan : StrictPlan)
    (broker : Option BrokerDecision) : Execution :=
  runTool (planCheck rules plan) broker plan.raw

theorem sync_deny_never_executes (broker : Option BrokerDecision) (input : Invocation) :
    (runTool .deny broker input).executed = false := rfl

/-- 没有 broker 时 ask fail closed。 -/
theorem ask_without_broker_fails_closed (input : Invocation) :
    (runTool .ask none input).executed = false := rfl

theorem broker_deny_does_not_execute (input : Invocation) :
    (runTool .ask (some .deny) input).executed = false := rfl

theorem broker_escalate_does_not_execute (input : Invocation) :
    (runTool .ask (some .escalate) input).executed = false := rfl

/-- broker 不能推翻同步 deny：无论它返回什么。 -/
theorem broker_cannot_override_deny (broker : Option BrokerDecision) (input : Invocation) :
    (runTool .deny broker input).executed = false := rfl

/-- allow once 用原始输入执行。 -/
theorem broker_allow_uses_original (input : Invocation) :
    (runTool .ask (some .allow) input).input = input := rfl

/-- modify 用替换后的完整输入执行。 -/
theorem broker_modify_replaces_input (input newInput : Invocation) :
    (runTool .ask (some (.modify newInput)) input).input = newInput := rfl

theorem broker_modify_executes (input newInput : Invocation) :
    (runTool .ask (some (.modify newInput)) input).executed = true := rfl

/-- 同步 allow 不经过 broker。 -/
theorem sync_allow_executes (broker : Option BrokerDecision) (input : Invocation) :
    (runTool .allow broker input).executed = true := rfl

/-- `evaluatePlan` 显式消费 `StrictPlan.required`。 -/
theorem evaluatePlan_consumes_required (rules : Rules) (plan : StrictPlan) :
    evaluatePlan rules plan = evaluate rules plan.astSafe plan.required := rfl

/-- 不安全的 plan 把整条 raw 命令作为唯一 required invocation 求值。 -/
theorem unsafe_plan_evaluates_raw (rules : Rules) (required : List Invocation) (raw : Invocation) :
    evaluatePlan rules (makePlan false required raw) = evaluate rules false [raw] := by
  simp [evaluatePlan, makePlan]

/-- 端到端：plan 求值为 deny 时，任何 broker 都无法让它执行。 -/
theorem plan_deny_never_executes (rules : Rules) (plan : StrictPlan)
    (h : evaluatePlan rules plan = .deny) :
    ∀ broker, (runPlan rules plan broker).executed = false := by
  intro broker
  simp [runPlan, planCheck, h, outcomeToCheck, runTool]

/-- 端到端：plan 求值为 ask 且没有 broker 时 fail closed。 -/
theorem plan_ask_without_broker_fails_closed (rules : Rules) (plan : StrictPlan)
    (h : evaluatePlan rules plan = .ask) :
    (runPlan rules plan none).executed = false := by
  simp [runPlan, planCheck, h, outcomeToCheck, runTool]

/-- 端到端：plan 求值为 allow 时直接执行原始输入。 -/
theorem plan_allow_executes (rules : Rules) (plan : StrictPlan)
    (h : evaluatePlan rules plan = .allow) (broker : Option BrokerDecision) :
    (runPlan rules plan broker).executed = true := by
  simp [runPlan, planCheck, h, outcomeToCheck, runTool]

/-! ## 5. Plan mode：只收紧、不放松 -/

inductive ToolClass where
  | readOnly
  | workspaceEdit
  | bash
  | network
  deriving Repr, DecidableEq

inductive Mode where
  | plan
  | build
  | edit
  | yolo
  deriving Repr, DecidableEq

/-- plan 只允许只读工具；build/edit/yolo 至少允许只读。 -/
def modeAllows : Mode → ToolClass → Bool
  | .plan, .readOnly => true
  | .plan, _ => false
  | .build, .readOnly => true
  | .build, .workspaceEdit => true
  | .build, .bash => true
  | .build, .network => true
  | .edit, .readOnly => true
  | .edit, .workspaceEdit => true
  | .edit, .bash => true
  | .edit, .network => true
  | .yolo, _ => true

/-- plan 的允许集合是任何原模式允许集合的子集。 -/
theorem plan_not_wider (m : Mode) (t : ToolClass) (h : modeAllows .plan t = true) :
    modeAllows m t = true := by
  cases m <;> cases t <;> simp_all [modeAllows]

structure SessionMode where
  mode : Mode
  prePlan : Option Mode := none
  deriving Repr

/-- 进入 plan：记住 pre-plan mode，只收紧。 -/
def enterPlan (s : SessionMode) : SessionMode :=
  { mode := .plan, prePlan := some s.mode }

/-- 批准退出恢复 pre-plan mode（缺省 build）；拒绝保持 plan。 -/
def exitPlan (approved : Bool) (s : SessionMode) : SessionMode :=
  if approved then { mode := s.prePlan.getD .build, prePlan := none } else s

theorem enter_plan_sets_mode (s : SessionMode) : (enterPlan s).mode = .plan := rfl

theorem enter_plan_remembers (s : SessionMode) : (enterPlan s).prePlan = some s.mode := rfl

/-- 批准退出恢复进入前的 mode。 -/
theorem exit_plan_restores (s : SessionMode) (m : Mode) (h : s.prePlan = some m) :
    (exitPlan true s).mode = m := by
  simp [exitPlan, h]

/-- 没有记录 pre-plan mode 时回落到 build。 -/
theorem exit_plan_defaults_build (s : SessionMode) (h : s.prePlan = none) :
    (exitPlan true s).mode = .build := by
  simp [exitPlan, h]

/-- 拒绝退出保持 plan。 -/
theorem exit_plan_rejected_keeps (s : SessionMode) (h : s.mode = .plan) :
    (exitPlan false s).mode = .plan := by
  simp [exitPlan, h]

/-- 进入 plan 后，任何工具的可执行性不会超过原模式。 -/
theorem enter_plan_tightens (s : SessionMode) (t : ToolClass)
    (h : modeAllows (enterPlan s).mode t = true) :
    modeAllows s.mode t = true := by
  simpa [enterPlan] using plan_not_wider s.mode t h

/-! ## 6. 汇总 -/

/-- ZCode 权限层与 plan mode 的核心不变量同时成立。 -/
theorem zcode_invariants
    (rules : Rules) (astSafe : Bool) (invs : List Invocation)
    (hd : invs.any (coveredBy rules.deny astSafe) = true)
    (input newInput : Invocation)
    (s : SessionMode) (m : Mode) (hm : s.prePlan = some m)
    (astUnsafeRequired : List Invocation) (raw : Invocation)
    (p : StrictPlan) (hpd : evaluatePlan rules p = .deny) :
    evaluate rules astSafe invs = .deny ∧
    (runTool .deny (some .allow) input).executed = false ∧
    (runTool .ask none input).executed = false ∧
    (runTool .ask (some .deny) input).executed = false ∧
    (runTool .ask (some (.modify newInput)) input).input = newInput ∧
    (exitPlan true s).mode = m ∧
    (makePlan false astUnsafeRequired raw).required = [raw] ∧
    (∀ t, modeAllows .plan t = true → modeAllows m t = true) ∧
    planCheck rules p = .deny ∧
    (∀ broker, (runPlan rules p broker).executed = false) := by
  refine ⟨deny_if_any rules astSafe invs hd,
          sync_deny_never_executes (some .allow) input,
          ask_without_broker_fails_closed input,
          broker_deny_does_not_execute input,
          broker_modify_replaces_input input newInput,
          exit_plan_restores s m hm,
          unsafe_plan_single_invocation astUnsafeRequired raw,
          ?_, ?_, ?_⟩
  · intro t ht
    exact plan_not_wider m t ht
  · simp [planCheck, hpd, outcomeToCheck]
  · exact plan_deny_never_executes rules p hpd

end ZCode
