import Harness.Framework
import ThirdPartyAnalysis.FreeHand

/-! FreeHand 接入通用框架：上下文 lens + 单调 step。 -/

namespace FreeHandFramework

open FreeHand

/-- 模型可见上下文 = transcript；写回替换 transcript，保留元数据。 -/
def contextLens : Harness.Lens FreeHand.State FreeHand.Transcript where
  get s := s.items
  put s t := { s with items := t }
  get_put _ _ := rfl
  put_get _ := rfl

/-- `step` 的轮次与成本不变量。 -/
def monotone (cfg : FreeHand.Config) (elapsed : Nat) :
    Harness.MonotoneStep FreeHand.State FreeHand.Reply where
  step := FreeHand.step cfg elapsed
  turn s := s.turn
  cost s := s.cost
  turn_mono := FreeHand.step_turn_ge cfg elapsed
  turn_le := FreeHand.step_turn_le cfg elapsed
  cost_mono := FreeHand.step_cost_ge cfg elapsed

theorem lens_get_put (s : FreeHand.State) (t : FreeHand.Transcript) :
    contextLens.get (contextLens.put s t) = t :=
  Harness.Lens.get_put' contextLens s t

theorem lens_put_get (s : FreeHand.State) :
    contextLens.put s (contextLens.get s) = s :=
  Harness.Lens.put_get' contextLens s

/-- fuel 轮次上界是框架定理的直接实例。 -/
theorem fuel_turn_bound (cfg : FreeHand.Config) (elapsed n : Nat)
    (s : FreeHand.State) (rs : List FreeHand.Reply) :
    (Harness.MonotoneStep.run (monotone cfg elapsed) n s rs).turn ≤ s.turn + n :=
  Harness.MonotoneStep.run_turn_le (monotone cfg elapsed) n s rs

/-- 成本单调是框架定理的直接实例。 -/
theorem fuel_cost_monotone (cfg : FreeHand.Config) (elapsed n : Nat)
    (s : FreeHand.State) (rs : List FreeHand.Reply) :
    s.cost ≤ (Harness.MonotoneStep.run (monotone cfg elapsed) n s rs).cost :=
  Harness.MonotoneStep.run_cost_ge (monotone cfg elapsed) n s rs

end FreeHandFramework
