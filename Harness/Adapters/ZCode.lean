import Harness.Framework
import ThirdPartyAnalysis.ZCode

/-! ZCode 接入通用框架：broker gate + plan 单调性。 -/

namespace ZCodeFramework

open ZCode

/-- 把 ZCode 的执行结果映射到框架的 `Execution`。 -/
def toHarnessExec (e : ZCode.Execution) : Harness.Execution ZCode.Invocation where
  executed := e.executed
  input := e.input

/-- 包装后的执行函数：状态与输入保持 ZCode 语义。 -/
def run (c : ZCode.Check) (b : Option ZCode.BrokerDecision)
    (i : ZCode.Invocation) : Harness.Execution ZCode.Invocation :=
  toHarnessExec (ZCode.runTool c b i)

/-- ZCode 的执行门控满足框架的 GateAlgebra。 -/
def gateAlgebra : Harness.GateAlgebra ZCode.Check ZCode.BrokerDecision
    ZCode.Invocation where
  deny := .deny
  ask := .ask
  brokerDeny := .deny
  modify := .modify
  run := run
  deny_no_exec := by
    intro b i
    simp [run, toHarnessExec]
    exact ZCode.sync_deny_never_executes b i
  ask_none_no_exec := by
    intro i
    simp [run, toHarnessExec]
    exact ZCode.ask_without_broker_fails_closed i
  broker_deny_no_exec := by
    intro i
    simp [run, toHarnessExec]
    exact ZCode.broker_deny_does_not_execute i
  modify_executes := by
    intro i j
    simp [run, toHarnessExec]
    exact ZCode.broker_modify_executes i j
  modify_input := by
    intro i j
    simp [run, toHarnessExec]
    exact ZCode.broker_modify_replaces_input i j

/-- ZCode 的 plan mode 满足框架的 PlanAlgebra。 -/
def planAlgebra : Harness.PlanAlgebra ZCode.Mode ZCode.ToolClass where
  allows := ZCode.modeAllows
  plan := .plan
  plan_subset := by
    intro m t h
    exact ZCode.plan_not_wider m t h

/-- 具体地：plan 允许的工具在原模式下也允许。 -/
theorem plan_subset_instance (m : ZCode.Mode) (t : ZCode.ToolClass)
    (h : ZCode.modeAllows .plan t = true) : ZCode.modeAllows m t = true :=
  planAlgebra.plan_subset m t h

end ZCodeFramework
