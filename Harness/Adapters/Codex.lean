import Harness.Framework
import ThirdPartyAnalysis.Codex

/-! Codex 接入通用框架：`Safety` 是 gate 的同步判定。 -/

namespace CodexFramework

open Codex

/-- 补丁安全结果映射到通用 gate 的三种同步判定。 -/
def safetyToCheck : Codex.Safety → Harness.Check
  | .autoApprove => .allow
  | .askUser => .ask
  | .reject _ => .deny

theorem reject_maps_deny (r : String) : safetyToCheck (.reject r) = .deny := rfl

theorem ask_maps_ask : safetyToCheck .askUser = .ask := rfl

theorem auto_maps_allow : safetyToCheck .autoApprove = .allow := rfl

/-- `assessPatch` 的空补丁分支一定映射到 deny。 -/
theorem assessPatch_empty_maps_deny (constrained sandboxAvailable outerSandbox : Bool)
    (p : Codex.AskForApproval) :
    safetyToCheck (Codex.assessPatch true constrained sandboxAvailable outerSandbox p) = .deny := by
  simp [Codex.assessPatch, safetyToCheck]

/-- `UnlessTrusted` 的非空补丁映射到 ask。 -/
theorem assessPatch_unless_trusted_maps_ask
    (constrained sandboxAvailable outerSandbox : Bool) :
    safetyToCheck
      (Codex.assessPatch false constrained sandboxAvailable outerSandbox .unlessTrusted) = .ask := by
  simp [Codex.assessPatch, safetyToCheck]

/-- 越界且无 sandbox 的 `Never` 补丁映射到 deny。 -/
theorem assessPatch_never_unconstrained_maps_deny
    (sandboxAvailable outerSandbox : Bool) :
    safetyToCheck
      (Codex.assessPatch false false sandboxAvailable outerSandbox .never) = .deny := by
  simp [Codex.assessPatch, Codex.rejectsSandboxApproval, safetyToCheck]

/-- 约束在可写路径且 sandbox 可用时自动批准，映射到 allow。 -/
theorem assessPatch_constrained_sandboxed_maps_allow :
    safetyToCheck (Codex.assessPatch false true true false .onRequest) = .allow := by
  simp [Codex.assessPatch, safetyToCheck]

/-- 组合 `guard` 的 forbidden 分支映射到 deny。 -/
theorem guard_forbidden_maps_deny (r : Codex.Request)
    (h : Codex.policyDecision r = .forbidden) :
    safetyToCheck (Codex.guard r) = .deny := by
  cases hw : r.write with
  | none => simp [Codex.guard, hw, Codex.policySafety, h, safetyToCheck]
  | some p =>
      cases hc : Codex.canWrite r.sandbox p with
      | true => simp [Codex.guard, hw, hc, Codex.policySafety, h, safetyToCheck]
      | false => simp [Codex.guard, hw, hc, safetyToCheck]

/-- 把 Codex 的安全判定接到通用 gate 上；输入是模型提交的命令 token 序列。 -/
def runSafety (s : Codex.Safety) (broker : Option (Harness.BrokerDecision Codex.Command))
    (input : Codex.Command) : Harness.Execution Codex.Command :=
  Harness.gateRun (safetyToCheck s) broker input

/-- forbidden 的 guard 结果经 gate 后永不执行。 -/
theorem guard_forbidden_no_exec (r : Codex.Request)
    (h : Codex.policyDecision r = .forbidden)
    (broker : Option (Harness.BrokerDecision Codex.Command)) (input : Codex.Command) :
    (runSafety (Codex.guard r) broker input).executed = false := by
  simp [runSafety, guard_forbidden_maps_deny r h, Harness.gateRun]

/-- Codex 的 `Safety` 接入 GateAlgebra：`reject` 是 deny，`askUser` 是 ask。 -/
def gateAlgebra : Harness.GateAlgebra Codex.Safety
    (Harness.BrokerDecision Codex.Command) Codex.Command where
  deny := .reject ""
  ask := .askUser
  brokerDeny := .deny
  modify := .modify
  run := runSafety
  deny_no_exec := by
    intro b i
    simp [runSafety, safetyToCheck, Harness.gateRun]
  ask_none_no_exec := by
    intro i
    simp [runSafety, safetyToCheck, Harness.gateRun]
  broker_deny_no_exec := by
    intro i
    simp [runSafety, safetyToCheck, Harness.gateRun]
  modify_executes := by
    intro i j
    simp [runSafety, safetyToCheck, Harness.gateRun]
  modify_input := by
    intro i j
    simp [runSafety, safetyToCheck, Harness.gateRun]

/-- Codex 的 deny-wins 是 gate 之前的同步判定；这里只接入 `Safety`。 -/
theorem deny_wins_maps (cmds : List (List Codex.Decision))
    (h : ∃ c ∈ cmds, Codex.Decision.forbidden ∈ c) :
    Codex.evalCommands cmds = some .forbidden :=
  Codex.compound_forbidden cmds h

end CodexFramework
