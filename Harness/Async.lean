import Harness.Calculus

/-!
# 异步交错语义：组件、调度、非干扰、公平性

`System` 是单组件一步。真实 harness 通常是多个组件并发推进。
本文件补：

- `AsyncSystem`：按 id 查找的组件集合；
- `AsyncSystem.step`：调度器选一个组件走一步；
- `run`：给定调度序列执行；
- `run_untouched`：调度没碰到的组件状态不变（非干扰）；
- `InfinitelyOften` / `fair_schedule_reaches`：公平调度会碰到持续 enabled 的组件。

不包含：真实线程、取消竞态、概率调度器。
-/

namespace Harness.Async

open Harness.Unified

structure AsyncSystem (S C Cmd Cap : Type) where
  comp : Nat → Option (System S C Cmd Cap)

abbrev AState (S : Type) := Nat → S

/-- 组件 `i` 当前可走一步。 -/
def AsyncSystem.enabled (a : AsyncSystem S C Cmd Cap) (s : AState S) (i : Nat) : Prop :=
  ∃ m, a.comp i = some m ∧ (m.tick (s i)).isSome

/-- 调度器选 `i`，只推进 `i`，其他组件状态不动。 -/
def AsyncSystem.step (a : AsyncSystem S C Cmd Cap) (s : AState S) (i : Nat) :
    Option (AState S) :=
  match a.comp i with
  | none => none
  | some m =>
      match m.tick (s i) with
      | none => none
      | some (s', _) => some (fun j => if j = i then s' else s j)

theorem AsyncSystem.step_other (a : AsyncSystem S C Cmd Cap)
    (s s' : AState S) (i j : Nat) (hij : j ≠ i)
    (h : a.step s i = some s') : s' j = s j := by
  unfold AsyncSystem.step at h
  cases hc : a.comp i with
  | none => simp [hc] at h
  | some m =>
      cases ht : m.tick (s i) with
      | none => simp [hc, ht] at h
      | some p =>
          obtain ⟨s'', c⟩ := p
          simp [hc, ht] at h
          subst h
          simp [hij]


/-- 取消一个组件：从组件表移除；等价于永远不再被调度。 -/
def AsyncSystem.cancel (a : AsyncSystem S C Cmd Cap) (i : Nat) : AsyncSystem S C Cmd Cap :=
  { a with comp := fun j => if j = i then none else a.comp j }

theorem cancel_self_comp (a : AsyncSystem S C Cmd Cap) (i : Nat) :
    (a.cancel i).comp i = none := by
  simp [AsyncSystem.cancel]

theorem cancel_other_comp (a : AsyncSystem S C Cmd Cap) (i j : Nat)
    (hij : j ≠ i) : (a.cancel i).comp j = a.comp j := by
  simp [AsyncSystem.cancel, hij]

theorem cancelled_step_none (a : AsyncSystem S C Cmd Cap) (s : AState S) (i : Nat) :
    (a.cancel i).step s i = none := by
  simp [AsyncSystem.step, AsyncSystem.cancel]

/-- 超时只是取消的一种命名。 -/
def AsyncSystem.timeout (a : AsyncSystem S C Cmd Cap) (i : Nat) :
    AsyncSystem S C Cmd Cap :=
  a.cancel i

theorem timeout_step_none (a : AsyncSystem S C Cmd Cap) (s : AState S) (i : Nat) :
    (a.timeout i).step s i = none := by
  simp [AsyncSystem.timeout, cancelled_step_none]


/-- 取消 `j` 不影响 `j` 之外组件的 step 选择。 -/
theorem cancel_step_other (a : AsyncSystem S C Cmd Cap) (s : AState S)
    (i j : Nat) (hij : i ≠ j) :
    (a.cancel j).step s i = a.step s i := by
  simp [AsyncSystem.cancel, AsyncSystem.step, hij]

/-- 取消 `i` 之后，`i` 不再 step；这是取消的线性化点。 -/
theorem cancel_after_step_none (a : AsyncSystem S C Cmd Cap) (s s' : AState S) (i : Nat)
    (_h : a.step s i = some s') : (a.cancel i).step s' i = none :=
  cancelled_step_none a s' i

/-- 取消和 step 的竞争只有两种结果：
    step 先发生，之后被取消；或取消先发生，step 不再发生。 -/
theorem cancel_or_step (a : AsyncSystem S C Cmd Cap) (s : AState S) (i : Nat) :
    (a.cancel i).step s i = none ∧
    (∀ s', a.step s i = some s' → (a.cancel i).step s' i = none) := by
  constructor
  · exact cancelled_step_none a s i
  · intro s' h
    exact cancel_after_step_none a s s' i h

/-- 按调度序列执行。 -/
def AsyncSystem.run (a : AsyncSystem S C Cmd Cap) :
    List Nat → AState S → AState S
  | [], s => s
  | i :: rest, s =>
      match a.step s i with
      | none => s
      | some s' => a.run rest s'

/-- 调度从未碰 `i`，则 `i` 的状态保持不变。 -/
theorem AsyncSystem.run_untouched (a : AsyncSystem S C Cmd Cap)
    (sched : List Nat) (i : Nat) (hi : i ∉ sched) (s : AState S) :
    a.run sched s i = s i := by
  induction sched generalizing s with
  | nil => rfl
  | cons j js ih =>
      have hji : j ≠ i := by
        intro heq
        subst heq
        exact hi (by simp)
      have hi_tail : i ∉ js := by
        intro hmem
        exact hi (by simp [hmem])
      cases hs : a.step s j with
      | none =>
          simp [AsyncSystem.run, hs]
      | some s' =>
          simp [AsyncSystem.run, hs]
          rw [ih hi_tail s']
          exact AsyncSystem.step_other a s s' j i hji.symm hs

/-- 无限频繁调度：`i` 在任意后缀中至少出现一次。 -/
def InfinitelyOften (sched : Nat → Nat) (i : Nat) : Prop :=
  ∀ n, ∃ k, sched (n + k) = i

/-- 按无限调度执行 `n` 步。 -/
def AsyncSystem.runN (a : AsyncSystem S C Cmd Cap) (sched : Nat → Nat) :
    Nat → AState S → AState S
  | 0, s => s
  | n + 1, s =>
      match a.step s (sched n) with
      | none => s
      | some s' => a.runN sched n s'

/-- 公平调度会碰到持续 enabled 的组件，并在该步成功执行。 -/
theorem fair_schedule_reaches (a : AsyncSystem S C Cmd Cap)
    (sched : Nat → Nat) (i : Nat) (s : AState S)
    (hfair : InfinitelyOften sched i)
    (henabled : ∀ n, a.enabled (a.runN sched n s) i) :
    ∃ n, sched n = i ∧ (a.step (a.runN sched n s) i).isSome := by
  obtain ⟨k, hk⟩ := hfair 0
  obtain ⟨m, hm, ht⟩ := henabled k
  cases htick : m.tick ((a.runN sched k s) i) with
  | none => simp [htick] at ht
  | some p =>
      refine ⟨k, by simpa using hk, ?_⟩
      simp [AsyncSystem.step, hm, htick]

/-- 强公平：如果 `i` 无限频繁 enabled，则调度必须无限频繁选中 `i`。 -/
def StrongFair (a : AsyncSystem S C Cmd Cap) (sched : Nat → Nat) (s : AState S)
    (i : Nat) : Prop :=
  (∀ n, ∃ k, a.enabled (a.runN sched (n + k) s) i) →
    InfinitelyOften sched i

theorem strong_fair_selected (a : AsyncSystem S C Cmd Cap) (sched : Nat → Nat)
    (s : AState S) (i : Nat) (h : StrongFair a sched s i)
    (hen : ∀ n, ∃ k, a.enabled (a.runN sched (n + k) s) i) :
    InfinitelyOften sched i :=
  h hen


/-- 异步 bisimulation：每个组件在关系 `R i` 下逐步匹配。 -/
def AsyncBisim (a₁ a₂ : AsyncSystem S C Cmd Cap)
    (R : Nat → AState S → AState S → Prop) : Prop :=
  ∀ i s₁ s₂, R i s₁ s₂ →
    (a₁.step s₁ i = none ↔ a₂.step s₂ i = none) ∧
    (∀ s₁', a₁.step s₁ i = some s₁' →
      ∃ s₂', a₂.step s₂ i = some s₂' ∧ R i s₁' s₂') ∧
    (∀ s₂', a₂.step s₂ i = some s₂' →
      ∃ s₁', a₁.step s₁ i = some s₁' ∧ R i s₁' s₂')

theorem AsyncBisim.refl (a : AsyncSystem S C Cmd Cap) :
    AsyncBisim a a (fun _ => Eq) := by
  intro i s₁ s₂ h
  subst h
  constructor
  · rfl
  constructor
  · intro s' hs
    exact ⟨s', hs, rfl⟩
  · intro s' hs
    exact ⟨s', hs, rfl⟩

end Harness.Async
