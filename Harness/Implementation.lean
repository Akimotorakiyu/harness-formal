import Harness.Refinement

/-!
# 实现到抽象的 refinement 接口

这里不抽取 Rust/TS 代码；只把「实现系统 → 抽象 System」的关系写成可组合的
refinement，并给出两个已证实例：

- `Machine` → `machineToSystem`；
- board 的 claim → Task 的 claim。
-/

namespace Harness.Implementation

open Harness.Unified
open Harness.Orchestration (AgentId)

/-- 同一状态/命令/凭证类型下的行为等价 refinement。 -/
def Refines (impl spec : System S C Cmd Cap) : Prop :=
  ∀ n s, impl.run n s = spec.run n s

theorem refines_refl (m : System S C Cmd Cap) : Refines m m := by
  intro n s
  rfl

theorem refines_trans {m₁ m₂ m₃ : System S C Cmd Cap}
    (h₁ : Refines m₁ m₂) (h₂ : Refines m₂ m₃) : Refines m₁ m₃ := by
  intro n s
  rw [h₁, h₂]

/-- 单 agent 实现 `Machine.run` 细化到统一 `System.run`。 -/
theorem machine_refines_system (m : Machine S C A) :
    ∀ n s, m.run n s = (machineToSystem m).run n s :=
  Machine.run_eq_system m

/-- board 的 claim 在任务投影上细化到 Task claim。 -/
theorem board_claim_refines_task (b : Board) (id : Nat) (a : AgentId)
    (t : Harness.Orchestration.Task) (ht : b.task id = some t) (h : t.canClaim a) :
    (boardStep b () (.claim id a)).map (fun p => p.1.task id) =
      some (some (t.claim a h)) :=
  Harness.Refinement.board_claim_refines_task b id a t ht h

end Harness.Implementation
