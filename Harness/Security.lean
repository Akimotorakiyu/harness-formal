import Harness.Async

/-!
# 调度级标签非干扰

这里只建模最粗的 scope 标签：`low` / `high`。
若调度只碰 `high` 组件，则所有 `low` 组件的状态保持不变。
真正的信息流、动态标签、隐通道不在这个模型内。
-/

namespace Harness.Security

open Harness.Async

inductive Label where
  | low
  | high
  deriving DecidableEq, Repr

structure ScopedSystem (S C Cmd Cap : Type) where
  system : AsyncSystem S C Cmd Cap
  scope : Nat → Label

/-- 只调度 high 组件时，low 组件不受影响。 -/
theorem low_noninterference (sc : ScopedSystem S C Cmd Cap)
    (sched : List Nat) (s : AState S)
    (hhigh : ∀ j ∈ sched, sc.scope j = .high) :
    ∀ i, sc.scope i = .low → sc.system.run sched s i = s i := by
  refine AsyncSystem.run_untouched_set sc.system sched
    (fun i => sc.scope i = .low) ?_ s
  intro j hj hlow
  have hh := hhigh j hj
  rw [hh] at hlow
  cases hlow

/-- 若调度只碰 low，则 high 组件同样不会被调度触碰。 -/
theorem high_noninterference (sc : ScopedSystem S C Cmd Cap)
    (sched : List Nat) (s : AState S)
    (hlow : ∀ j ∈ sched, sc.scope j = .low) :
    ∀ i, sc.scope i = .high → sc.system.run sched s i = s i := by
  refine AsyncSystem.run_untouched_set sc.system sched
    (fun i => sc.scope i = .high) ?_ s
  intro j hj hhigh
  have hl := hlow j hj
  rw [hl] at hhigh
  cases hhigh

end Harness.Security
