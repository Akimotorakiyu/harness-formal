import Harness.Framework
import ThirdPartyAnalysis.Harness2

/-! Harness² 的 proposal 接受门接入通用 `GateAlgebra`：

`valid = true` 映射到 allow，`valid = false` 映射到 deny。这样
“非法 proposal 不进入 adopted harness” 就是框架的 deny 不执行定律。
Harness² 的递归/预算/selection 性质仍保留在 `ThirdPartyAnalysis/Harness2.lean`。
-/

namespace Harness2Framework

open Harness2

/-- validation 结果映射到 gate 的三值；Harness² 没有 ask 分支。 -/
inductive Acceptance where
  | allow
  | deny
  | ask
  deriving Repr, DecidableEq

def validityToAcceptance (valid : Bool) : Acceptance :=
  if valid then .allow else .deny

def acceptanceToCheck : Acceptance → Harness.Check
  | .allow => .allow
  | .deny => .deny
  | .ask => .ask

theorem valid_maps_allow : acceptanceToCheck (validityToAcceptance true) = .allow := rfl
theorem invalid_maps_deny : acceptanceToCheck (validityToAcceptance false) = .deny := rfl

/-- 用 validation 结果决定是否接受一个 proposal。 -/
def runAcceptance (valid : Bool) (broker : Option (Harness.BrokerDecision String))
    (input : String) : Harness.Execution String :=
  Harness.gateRun (acceptanceToCheck (validityToAcceptance valid)) broker input

theorem invalid_not_accepted (broker : Option (Harness.BrokerDecision String))
    (input : String) : (runAcceptance false broker input).executed = false := by
  simp [runAcceptance, validityToAcceptance, acceptanceToCheck, Harness.gateRun]

theorem valid_accepted (broker : Option (Harness.BrokerDecision String))
    (input : String) : (runAcceptance true broker input).executed = true := by
  simp [runAcceptance, validityToAcceptance, acceptanceToCheck, Harness.gateRun]

/-- proposal validation 接入 GateAlgebra。 -/
def gateAlgebra : Harness.GateAlgebra Acceptance
    (Harness.BrokerDecision String) String where
  deny := .deny
  ask := .ask
  brokerDeny := .deny
  modify := .modify
  run := fun a broker input => Harness.gateRun (acceptanceToCheck a) broker input
  deny_no_exec := by
    intro b i
    simp [acceptanceToCheck, Harness.gateRun]
  ask_none_no_exec := by
    intro i
    simp [acceptanceToCheck, Harness.gateRun]
  broker_deny_no_exec := by
    intro i
    simp [acceptanceToCheck, Harness.gateRun]
  modify_executes := by
    intro i j
    simp [acceptanceToCheck, Harness.gateRun]
  modify_input := by
    intro i j
    simp [acceptanceToCheck, Harness.gateRun]

end Harness2Framework
