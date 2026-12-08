import Harness.WorkflowSystem
import ThirdPartyAnalysis.Goose

/-! goose 接入通用框架：permission inspector 的三种判定映射到 `GateAlgebra`。

`Action.allow → Check.allow`，`Action.deny → Check.deny`，
`Action.requireApproval → Check.ask`。这样 goose 的 permission 结论直接满足
框架的“deny 不执行 / 无 broker fail closed / modify 替换输入”定律。
-/

namespace GooseFramework

open Goose

/-- permission inspector 的判定映射到通用 gate 的三值。 -/
def actionToCheck : Goose.Action → Harness.Check
  | .allow => .allow
  | .deny => .deny
  | .requireApproval _ => .ask

theorem allow_maps_allow : actionToCheck .allow = .allow := rfl
theorem deny_maps_deny : actionToCheck .deny = .deny := rfl
theorem ask_maps_ask (p : Option String) :
    actionToCheck (.requireApproval p) = .ask := rfl

/-- 用 goose 的判定跑一次工具调用；输入是工具参数/命令。 -/
def runTool (a : Goose.Action) (broker : Option (Harness.BrokerDecision String))
    (input : String) : Harness.Execution String :=
  Harness.gateRun (actionToCheck a) broker input

/-- deny 结论永不执行。 -/
theorem deny_no_exec (broker : Option (Harness.BrokerDecision String)) (input : String) :
    (runTool .deny broker input).executed = false := by
  simp [runTool, actionToCheck, Harness.gateRun]

/-- ask 结论在没有 broker 时 fail closed。 -/
theorem ask_none_no_exec (p : Option String) (input : String) :
    (runTool (.requireApproval p) none input).executed = false := by
  simp [runTool, actionToCheck, Harness.gateRun]

/-- allow 结论执行。 -/
theorem allow_exec (broker : Option (Harness.BrokerDecision String)) (input : String) :
    (runTool .allow broker input).executed = true := by
  simp [runTool, actionToCheck, Harness.gateRun]

/-- auto 模式下任何工具都执行。 -/
theorem inspect_auto_exec (user smart : PermConfig) (readOnly llmReadOnly : Bool)
    (tool : String) (broker : Option (Harness.BrokerDecision String)) (input : String) :
    (runTool (inspect .auto user smart readOnly llmReadOnly tool) broker input).executed = true := by
  simp [runTool, inspect, actionToCheck, Harness.gateRun]

/-- inspector 给出 deny 时，对应工具永不执行。 -/
theorem inspect_deny_no_exec (mode : Mode) (user smart : PermConfig)
    (readOnly llmReadOnly : Bool) (tool : String)
    (h : inspect mode user smart readOnly llmReadOnly tool = .deny)
    (broker : Option (Harness.BrokerDecision String)) (input : String) :
    (runTool (inspect mode user smart readOnly llmReadOnly tool) broker input).executed = false := by
  simp [runTool, h, actionToCheck, Harness.gateRun]

/-- inspector 给出 ask 且没有 broker 时，对应工具不执行。 -/
theorem inspect_ask_no_broker_no_exec (mode : Mode) (user smart : PermConfig)
    (readOnly llmReadOnly : Bool) (tool : String) (p : Option String)
    (h : inspect mode user smart readOnly llmReadOnly tool = .requireApproval p)
    (input : String) :
    (runTool (inspect mode user smart readOnly llmReadOnly tool) none input).executed = false := by
  simp [runTool, h, actionToCheck, Harness.gateRun]

/-- 非 auto 模式下，用户显式 NeverAllow 的工具永不执行。 -/
theorem user_never_no_exec (mode : Mode) (user smart : PermConfig)
    (readOnly llmReadOnly : Bool) (tool : String)
    (hmode : mode ≠ .auto) (huser : user.lookup tool = some .neverAllow)
    (broker : Option (Harness.BrokerDecision String)) (input : String) :
    (runTool (inspect mode user smart readOnly llmReadOnly tool) broker input).executed = false := by
  have hdeny := inspect_never_denies mode user smart readOnly llmReadOnly tool hmode huser
  exact inspect_deny_no_exec mode user smart readOnly llmReadOnly tool hdeny broker input

/-- Goose 的 permission 判定接入 GateAlgebra。 -/
def gateAlgebra : Harness.GateAlgebra Goose.Action
    (Harness.BrokerDecision String) String where
  deny := .deny
  ask := .requireApproval none
  brokerDeny := .deny
  modify := .modify
  run := runTool
  deny_no_exec := by
    intro b i
    simp [runTool, actionToCheck, Harness.gateRun]
  ask_none_no_exec := by
    intro i
    simp [runTool, actionToCheck, Harness.gateRun]
  broker_deny_no_exec := by
    intro i
    simp [runTool, actionToCheck, Harness.gateRun]
  modify_executes := by
    intro i j
    simp [runTool, actionToCheck, Harness.gateRun]
  modify_input := by
    intro i j
    simp [runTool, actionToCheck, Harness.gateRun]


/-! ## 完整 `System` 实例：goose 的 session 循环 -/

open Classical
open Harness.Unified
open Harness.WorkflowSystem

/-- 单次 goose session 的运行状态。`mode` 是 `WorkflowSystem` 的冻结定义。 -/
structure GooseRunState where
  mode : Goose.Mode := .auto
  user : Goose.PermConfig := {}
  smart : Goose.PermConfig := {}
  queue : List (String × Bool) := []
  current : Option (String × Bool) := none
  action : Option Goose.Action := none
  approval : Goose.ApprovalState := {}
  executed : List String := []
  events : List Nat := []

inductive GooseCmd where
  | request (tool : String) (readOnly : Bool)
  | inspect
  | confirm (permission : Goose.Permission)
  | execute
  | discard
  | nop
  deriving Repr

def GooseRunState.currentTool (s : GooseRunState) : Option String :=
  s.current.map Prod.fst

/-- 当前请求处于“等待人工确认”的状态。 -/
def GooseRunState.isWaiting (s : GooseRunState) : Prop :=
  ∃ tool ro p, s.current = some (tool, ro) ∧
    s.action = some (.requireApproval p) ∧ s.approval.executable tool = false

def GooseRunState.guard (s : GooseRunState) (_ : Unit) : GooseCmd → Prop
  | .request _ _ => True
  | .inspect => s.current = none ∧ s.queue ≠ []
  | .confirm _ => s.action ≠ none ∧ ∃ tool ro, s.current = some (tool, ro)
  | .execute =>
      match s.action with
      | some .allow => True
      | some (.requireApproval _) =>
          ∃ tool ro, s.current = some (tool, ro) ∧ s.approval.executable tool = true
      | _ => False
  | .discard => s.action ≠ none
  | .nop => False

def GooseRunState.apply (s : GooseRunState) : GooseCmd → GooseRunState
  | .request tool ro => { s with queue := s.queue ++ [(tool, ro)] }
  | .inspect =>
      match s.queue with
      | [] => s
      | (tool, ro) :: rest =>
          { s with
              queue := rest
              current := some (tool, ro)
              action := some (Goose.inspect s.mode s.user s.smart ro false tool) }
  | .confirm p =>
      match s.current with
      | some (tool, _) =>
          if p.executes then { s with approval := s.approval.allow tool }
          else { s with approval := s.approval.deny tool }
      | none => s
  | .execute =>
      match s.current with
      | some (tool, _) =>
          { s with executed := tool :: s.executed, current := none, action := none }
      | none => s
  | .discard => { s with current := none, action := none }
  | .nop => s

noncomputable def step (s : GooseRunState) (_ : Unit) (c : GooseCmd) :
    Option (GooseRunState × Unit) :=
  if _h : s.guard () c then some (s.apply c, ()) else none

theorem step_guard (s : GooseRunState) (κ : Unit) (c : GooseCmd)
    (s' : GooseRunState) (κ' : Unit) (h : step s κ c = some (s', κ')) :
    s.guard κ c := by
  unfold step at h
  split at h
  · rename_i hg
    exact hg
  · simp at h

def cmdCode : GooseCmd → Nat
  | .request _ _ => 1
  | .inspect => 2
  | .confirm _ => 3
  | .execute => 4
  | .discard => 5
  | .nop => 0

def commit (s : GooseRunState) (c : GooseCmd) : GooseRunState :=
  { s with events := cmdCode c :: s.events }

/-- 策略：request → inspect → execute/discard；等待确认时停住。 -/
def GooseRunState.policy (s : GooseRunState) : GooseCmd :=
  if s.current = none then
    if s.queue = [] then .nop else .inspect
  else
    match s.action with
    | some .allow => .execute
    | some .deny => .discard
    | some (.requireApproval _) =>
        match s.current with
        | some (tool, _) => if s.approval.executable tool then .execute else .nop
        | none => .nop
    | none => .discard

def halt (s : GooseRunState) (_ : GooseCmd) : Bool :=
  s.queue = [] && s.current = none

noncomputable def gooseSystem : System GooseRunState GooseRunState GooseCmd Unit where
  view s := s
  policy := GooseRunState.policy
  current _ := some ()
  guard := GooseRunState.guard
  step := step
  commit := commit
  halt := halt
  step_guard := step_guard

theorem apply_mode (s : GooseRunState) (c : GooseCmd) :
    (s.apply c).mode = s.mode := by
  cases c with
  | request _ _ => rfl
  | inspect => cases hq : s.queue <;> simp [GooseRunState.apply, hq]
  | confirm p =>
      cases hc : s.current <;> cases p <;> simp [GooseRunState.apply, hc, Permission.executes]
  | execute =>
      cases hc : s.current <;> simp [GooseRunState.apply, hc]
  | discard => rfl
  | nop => rfl

theorem step_mode (s : GooseRunState) (κ : Unit) (c : GooseCmd)
    (s' : GooseRunState) (κ' : Unit) (h : step s κ c = some (s', κ')) :
    s'.mode = s.mode := by
  unfold step at h
  split at h
  · simp at h
    cases h
    exact apply_mode s c
  · simp at h

theorem commit_mode (s : GooseRunState) (c : GooseCmd) :
    (commit s c).mode = s.mode := rfl

/-- approval 是外部恢复点：selection waiting 时由 `resume` 处理 confirm。 -/
def waiting (s : GooseRunState) : Prop :=
  s.isWaiting

noncomputable def resume (s : GooseRunState) (c : GooseCmd) :
    Option (GooseRunState × Unit) :=
  match c with
  | .confirm _ =>
      if waiting s then
        if s.guard () c then some (s.apply c, ()) else none
      else none
  | _ => none

theorem resume_waiting (s : GooseRunState) (c : GooseCmd)
    (s' : GooseRunState) (κ' : Unit) (h : resume s c = some (s', κ')) :
    waiting s := by
  cases c with
  | confirm p =>
      simp only [resume] at h
      split at h
      · rename_i hw
        exact hw
      · simp at h
  | request _ _ => simp [resume] at h
  | inspect => simp [resume] at h
  | execute => simp [resume] at h
  | discard => simp [resume] at h
  | nop => simp [resume] at h

theorem resume_mode (s : GooseRunState) (c : GooseCmd)
    (s' : GooseRunState) (κ' : Unit) (h : resume s c = some (s', κ')) :
    s'.mode = s.mode := by
  cases c with
  | confirm p =>
      simp only [resume] at h
      split at h
      · split at h
        · simp at h
          cases h
          exact apply_mode s (.confirm p)
        · simp at h
      · simp at h
  | request _ _ => simp [resume] at h
  | inspect => simp [resume] at h
  | execute => simp [resume] at h
  | discard => simp [resume] at h
  | nop => simp [resume] at h

/-- goose 的完整统一实例：mode 冻结，approval 由外部 `resume` 恢复。 -/
noncomputable def gooseWorkflowSystem :
    WorkflowSystem Goose.Mode GooseRunState GooseRunState GooseCmd Unit where
  definition s := s.mode
  system _ := gooseSystem
  waiting := waiting
  resume := resume
  step_definition := by
    intro s κ c s' κ' h
    exact step_mode s κ c s' κ' h
  commit_definition := by
    intro s c
    rfl
  resume_definition := by
    intro s c s' κ' h
    exact resume_mode s c s' κ' h
  resume_guard := by
    intro s c s' κ' h
    exact resume_waiting s c s' κ' h

theorem goose_runWith_definition (cs : List GooseCmd) (s : GooseRunState) :
    (gooseWorkflowSystem.runWith cs s).mode = s.mode :=
  Harness.WorkflowSystem.runWith_definition gooseWorkflowSystem cs s

end GooseFramework
