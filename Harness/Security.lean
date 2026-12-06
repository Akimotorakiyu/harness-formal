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


/-- 每个组件状态各自带标签；标签在低组件被高动作推进时保持不变。 -/
structure DynamicScopedSystem (S C Cmd Cap : Type) where
  system : AsyncSystem S C Cmd Cap
  label : S → Label

/-- 动态标签下的低组件非干扰。 -/
theorem dynamic_low_untouched (sc : DynamicScopedSystem S C Cmd Cap)
    (sched : List Nat) (s : AState S)
    (hstable : ∀ s s' j, sc.system.step s j = some s' →
      ∀ i, sc.label (s' i) = sc.label (s i))
    (hhigh : ∀ j ∈ sched, sc.label (s j) = .high) :
    ∀ i, sc.label (s i) = .low → sc.system.run sched s i = s i := by
  induction sched generalizing s with
  | nil => intro i _; rfl
  | cons j js ih =>
      have hhighj : sc.label (s j) = .high := hhigh j (by simp)
      have htail : ∀ k ∈ js, sc.label (s k) = .high := by
        intro k hk
        exact hhigh k (by simp [hk])
      intro i hi
      have hji : j ≠ i := by
        intro heq
        subst i
        rw [hi] at hhighj
        cases hhighj
      cases hs : sc.system.step s j with
      | none => simp [AsyncSystem.run, hs]
      | some s' =>
          simp [AsyncSystem.run, hs]
          have htail' : ∀ k ∈ js, sc.label (s' k) = .high := by
            intro k hk
            rw [hstable s s' j hs k]
            exact htail k hk
          have hlow' : sc.label (s' i) = .low := by
            rw [hstable s s' j hs i]
            exact hi
          rw [ih s' htail' i hlow']
          exact AsyncSystem.step_other sc.system s s' j i hji.symm hs

end Harness.Security
