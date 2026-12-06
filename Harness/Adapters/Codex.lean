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

/-- 把 Codex 的安全判定接到通用 gate 上。 -/
def runSafety (s : Codex.Safety) (broker : Option (Harness.BrokerDecision Unit))
    (_input : Unit) : Harness.Execution Unit :=
  Harness.gateRun (safetyToCheck s) broker ()

/-- Codex 的 `Safety` 接入 GateAlgebra：`reject` 是 deny，`askUser` 是 ask。 -/
def gateAlgebra : Harness.GateAlgebra Codex.Safety (Harness.BrokerDecision Unit) Unit where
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
