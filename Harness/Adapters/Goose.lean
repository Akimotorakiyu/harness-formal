import Harness.Framework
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

end GooseFramework
