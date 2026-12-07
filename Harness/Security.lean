import Harness.Async

/-!
# 调度级标签非干扰

这里建模最粗的 `low` / `high` scope 标签，以及随组件状态变化的动态标签
（`DynamicScopedSystem` / `DynamicRun`）。
若调度只碰 `high` 组件，则所有 `low` 组件的状态保持不变。
真正的信息流与隐通道仍不在这个模型内。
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


/-- 动态标签调度：只有当前标签为 high 的组件才允许被选中。 -/
inductive DynamicRun (a : AsyncSystem S C Cmd Cap) (label : S → Label) :
    AState S → List Nat → AState S → Prop where
  | nil (s : AState S) : DynamicRun a label s [] s
  | cons {s s' s'' : AState S} {j : Nat} {rest : List Nat} :
      label (s j) = .high →
      a.step s j = some s' →
      DynamicRun a label s' rest s'' →
      DynamicRun a label s (j :: rest) s''

/-- 动态标签调度下，low 组件状态保持不变。 -/
theorem DynamicRun.low_untouched (a : AsyncSystem S C Cmd Cap)
    (label : S → Label) {s s' : AState S} {sched : List Nat} {i : Nat}
    (h : DynamicRun a label s sched s')
    (hi : label (s i) = .low) : s' i = s i := by
  induction h with
  | nil => rfl
  | cons hlabel hstep hrest ih =>
      rename_i s0 s1 s2 j0 rest
      have hji : j0 ≠ i := by
        intro heq
        subst i
        rw [hi] at hlabel
        cases hlabel
      have hstep_i : s1 i = s0 i :=
        AsyncSystem.step_other a s0 s1 j0 i hji.symm hstep
      have hi' : label (s1 i) = .low := by
        rw [hstep_i]
        exact hi
      rw [ih hi', hstep_i]


theorem DynamicRun.low_label (a : AsyncSystem S C Cmd Cap)
    (label : S → Label) {s s' : AState S} {sched : List Nat} {i : Nat}
    (h : DynamicRun a label s sched s')
    (hi : label (s i) = .low) : label (s' i) = .low := by
  rw [DynamicRun.low_untouched a label h hi]
  exact hi


theorem DynamicRun.append (a : AsyncSystem S C Cmd Cap)
    (label : S → Label) {s s' s'' : AState S} {sched1 sched2 : List Nat}
    (h1 : DynamicRun a label s sched1 s')
    (h2 : DynamicRun a label s' sched2 s'') :
    DynamicRun a label s (sched1 ++ sched2) s'' := by
  induction h1 with
  | nil => simpa using h2
  | cons hlabel hstep hrest ih =>
      exact DynamicRun.cons hlabel hstep (ih h2)

end Harness.Security
