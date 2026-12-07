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


/-- 带命令的异步 step，用于 trace；`step` 是它的投影。 -/
def AsyncSystem.stepCmd (a : AsyncSystem S C Cmd Cap) (s : AState S) (i : Nat) :
    Option (AState S × Cmd) :=
  match a.comp i with
  | none => none
  | some m =>
      match m.tick (s i) with
      | none => none
      | some (s', c) => some (fun j => if j = i then s' else s j, c)

theorem stepCmd_fst (a : AsyncSystem S C Cmd Cap) (s : AState S) (i : Nat) :
    (a.stepCmd s i).map Prod.fst = a.step s i := by
  unfold AsyncSystem.stepCmd AsyncSystem.step
  cases hc : a.comp i with
  | none => simp
  | some m =>
      cases ht : m.tick (s i) with
      | none => simp [ht]
      | some p =>
          obtain ⟨s', c⟩ := p
          simp [ht]

inductive AsyncTrace (a : AsyncSystem S C Cmd Cap) :
    AState S → List (Nat × Cmd) → AState S → Prop where
  | nil (s : AState S) : AsyncTrace a s [] s
  | step {s s' : AState S} {i : Nat} {c : Cmd} {rest : List (Nat × Cmd)} {s'' : AState S} :
      a.stepCmd s i = some (s', c) →
      AsyncTrace a s' rest s'' →
      AsyncTrace a s ((i, c) :: rest) s''

/-- 按调度执行，返回最终状态和实际命令 trace。 -/
def AsyncSystem.runTrace (a : AsyncSystem S C Cmd Cap) :
    List Nat → AState S → AState S × List (Nat × Cmd)
  | [], s => (s, [])
  | i :: rest, s =>
      match a.stepCmd s i with
      | none => (s, [])
      | some (s', c) =>
          let r := a.runTrace rest s'
          (r.1, (i, c) :: r.2)

theorem runTrace_trace (a : AsyncSystem S C Cmd Cap) :
    ∀ sched s, AsyncTrace a s (a.runTrace sched s).2 (a.runTrace sched s).1 := by
  intro sched
  induction sched with
  | nil => intro s; exact AsyncTrace.nil s
  | cons i rest ih =>
      intro s
      unfold AsyncSystem.runTrace
      cases hs : a.stepCmd s i with
      | none => simp; exact AsyncTrace.nil s
      | some p =>
          obtain ⟨s', c⟩ := p
          simp
          exact AsyncTrace.step hs (ih s')

/-- 按调度序列执行。 -/
def AsyncSystem.run (a : AsyncSystem S C Cmd Cap) :
    List Nat → AState S → AState S
  | [], s => s
  | i :: rest, s =>
      match a.step s i with
      | none => s
      | some s' => a.run rest s'


/-- 有限宽度上的 round-robin 选择器。 -/
def roundRobin (width : Nat) (n : Nat) : Nat := n % width

/-- round-robin 对每个 `i < width` 都无限次选中。 -/
theorem round_robin_infinite (width i : Nat) (hi : i < width) :
    ∀ k, ∃ n, k ≤ n ∧ roundRobin width n = i := by
  intro k
  refine ⟨k * width + i, ?_, ?_⟩
  · have hw : 0 < width := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
    have hk : k ≤ k * width := by
      calc k = k * 1 := by rw [Nat.mul_one]
        _ ≤ k * width := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hw)
    omega
  · unfold roundRobin
    rw [Nat.add_mod]
    have hzero : k * width % width = 0 := by
      rw [Nat.mul_comm, Nat.mul_mod_right]
    rw [hzero]
    simp [Nat.mod_eq_of_lt hi]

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


/-- 调度从未碰某组组件时，该组所有组件状态不变。 -/
theorem AsyncSystem.run_untouched_set (a : AsyncSystem S C Cmd Cap)
    (sched : List Nat) (P : Nat → Prop)
    (h : ∀ j ∈ sched, ¬ P j) (s : AState S) :
    ∀ i, P i → a.run sched s i = s i := by
  induction sched generalizing s with
  | nil => intro i _; rfl
  | cons j js ih =>
      have hPj : ¬ P j := h j (by simp)
      have htail : ∀ k ∈ js, ¬ P k := by
        intro k hk
        exact h k (by simp [hk])
      intro i hiP
      have hji : j ≠ i := by
        intro heq
        subst i
        exact hPj hiP
      cases hs : a.step s j with
      | none =>
          simp [AsyncSystem.run, hs]
      | some s' =>
          simp [AsyncSystem.run, hs]
          rw [ih htail s' i hiP]
          exact AsyncSystem.step_other a s s' j i hji.symm hs

/-- 无限频繁调度：`i` 在任意后缀中至少出现一次。 -/
def InfinitelyOften (sched : Nat → Nat) (i : Nat) : Prop :=
  ∀ n, ∃ k, sched (n + k) = i


theorem roundRobin_infinitelyOften (width i : Nat) (hi : i < width) :
    InfinitelyOften (roundRobin width) i := by
  intro n
  obtain ⟨m, hm, hmod⟩ := round_robin_infinite width i hi n
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨k, hmod⟩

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


theorem roundRobin_strongFair (a : AsyncSystem S C Cmd Cap)
    (width i : Nat) (hi : i < width) (s : AState S) :
    StrongFair a (roundRobin width) s i := by
  intro _
  exact roundRobin_infinitelyOften width i hi

theorem strong_fair_selected (a : AsyncSystem S C Cmd Cap) (sched : Nat → Nat)
    (s : AState S) (i : Nat) (h : StrongFair a sched s i)
    (hen : ∀ n, ∃ k, a.enabled (a.runN sched (n + k) s) i) :
    InfinitelyOften sched i :=
  h hen


/-- 异步 bisimulation：每个组件在关系 `R i` 下逐步匹配。 -/
def AsyncBisim (a₁ a₂ : AsyncSystem S C Cmd Cap)
    (R : Nat → S → S → Prop) : Prop :=
  ∀ i (s₁ s₂ : AState S), R i (s₁ i) (s₂ i) →
    (a₁.step s₁ i = none ↔ a₂.step s₂ i = none) ∧
    (∀ s₁', a₁.step s₁ i = some s₁' →
      ∃ s₂', a₂.step s₂ i = some s₂' ∧ R i (s₁' i) (s₂' i)) ∧
    (∀ s₂', a₂.step s₂ i = some s₂' →
      ∃ s₁', a₁.step s₁ i = some s₁' ∧ R i (s₁' i) (s₂' i))


/-- 命令敏感的异步 bisimulation：同一次调度必须产生同一个命令。 -/
def AsyncBisimCmd (a₁ a₂ : AsyncSystem S C Cmd Cap)
    (R : Nat → S → S → Prop) : Prop :=
  ∀ i (s₁ s₂ : AState S), R i (s₁ i) (s₂ i) →
    ∀ c s₁', a₁.stepCmd s₁ i = some (s₁', c) →
      ∃ s₂', a₂.stepCmd s₂ i = some (s₂', c) ∧ R i (s₁' i) (s₂' i)



/-- 命令敏感 bisimulation 给出前向 state simulation。 -/
theorem AsyncBisimCmd.step_forward {a₁ a₂ : AsyncSystem S C Cmd Cap}
    {R : Nat → S → S → Prop} (h : AsyncBisimCmd a₁ a₂ R)
    (i : Nat) (s₁ s₂ : AState S) (hr : R i (s₁ i) (s₂ i)) :
    ∀ s₁', a₁.step s₁ i = some s₁' →
      ∃ s₂', a₂.step s₂ i = some s₂' ∧ R i (s₁' i) (s₂' i) := by
  intro s₁' hstep
  rw [← stepCmd_fst a₁ s₁ i] at hstep
  obtain ⟨p, hp, hfst⟩ := Option.map_eq_some_iff.mp hstep
  obtain ⟨s₁c, c⟩ := p
  have hs : s₁c = s₁' := by simpa using hfst
  subst s₁c
  have hc : a₁.stepCmd s₁ i = some (s₁', c) := hp
  obtain ⟨s₂', h₂, hR⟩ := h i s₁ s₂ hr c s₁' hc
  refine ⟨s₂', ?_, hR⟩
  rw [← stepCmd_fst a₂ s₂ i]
  exact Option.map_eq_some_iff.mpr ⟨(s₂', c), h₂, rfl⟩


/-- 双方命令敏感模拟 + 对称关系 ⇒ 异步 bisimulation。 -/
theorem AsyncBisimCmd.toBisim {a₁ a₂ : AsyncSystem S C Cmd Cap}
    {R : Nat → S → S → Prop}
    (h₁₂ : AsyncBisimCmd a₁ a₂ R) (h₂₁ : AsyncBisimCmd a₂ a₁ R)
    (hsym : ∀ i a b, R i a b → R i b a) :
    AsyncBisim a₁ a₂ R := by
  intro i s₁ s₂ hR
  constructor
  · constructor
    · intro hnone
      cases h₂ : a₂.step s₂ i with
      | none => rfl
      | some s₂' =>
          obtain ⟨s₁', h₁, _⟩ :=
            h₂₁.step_forward i s₂ s₁ (hsym i (s₁ i) (s₂ i) hR) s₂' h₂
          rw [hnone] at h₁
          cases h₁
    · intro hnone
      cases h₁ : a₁.step s₁ i with
      | none => rfl
      | some s₁' =>
          obtain ⟨s₂', h₂, _⟩ :=
            h₁₂.step_forward i s₁ s₂ hR s₁' h₁
          rw [hnone] at h₂
          cases h₂
  · constructor
    · intro s₁' h₁
      exact h₁₂.step_forward i s₁ s₂ hR s₁' h₁
    · intro s₂' h₂
      obtain ⟨s₁', h₁, hR'⟩ :=
        h₂₁.step_forward i s₂ s₁ (hsym i (s₁ i) (s₂ i) hR) s₂' h₂
      exact ⟨s₁', h₁, hsym i (s₂' i) (s₁' i) hR'⟩

theorem stepCmd_component_same (a : AsyncSystem S C Cmd Cap)
    (s₁ s₂ : AState S) (i : Nat) (h : s₁ i = s₂ i) :
    (a.stepCmd s₁ i).map (fun p => (p.1 i, p.2)) =
      (a.stepCmd s₂ i).map (fun p => (p.1 i, p.2)) := by
  unfold AsyncSystem.stepCmd
  rw [h]
  cases hc : a.comp i with
  | none => simp
  | some m =>
      cases ht : m.tick (s₂ i) with
      | none => simp [ht]
      | some p =>
          obtain ⟨s', c⟩ := p
          simp [ht]

theorem AsyncBisimCmd.refl (a : AsyncSystem S C Cmd Cap) :
    AsyncBisimCmd a a (fun _ => Eq) := by
  intro i s₁ s₂ hR c s₁' hstep
  have hmap := stepCmd_component_same a s₁ s₂ i hR
  rw [hstep] at hmap
  cases hs2 : a.stepCmd s₂ i with
  | none => simp [hs2] at hmap
  | some p =>
      obtain ⟨s₂', c₂⟩ := p
      simp [hs2] at hmap
      obtain ⟨hstate, hcmd⟩ := hmap
      subst hcmd
      exact ⟨s₂', rfl, hstate⟩

/-- 只比较组件 `i` 的 step 结果。 -/
theorem step_component_same (a : AsyncSystem S C Cmd Cap)
    (s₁ s₂ : AState S) (i : Nat) (h : s₁ i = s₂ i) :
    (a.step s₁ i).map (fun s' => s' i) = (a.step s₂ i).map (fun s' => s' i) := by
  unfold AsyncSystem.step
  cases hc : a.comp i with
  | none => simp
  | some m =>
      cases ht : m.tick (s₁ i) with
      | none =>
          have ht2 : m.tick (s₂ i) = none := by
            rw [← h]
            exact ht
          simp [ht, ht2]
      | some p =>
          have ht2 : m.tick (s₂ i) = some p := by
            rw [← h]
            exact ht
          simp [ht, ht2]

theorem AsyncBisim.refl (a : AsyncSystem S C Cmd Cap) :
    AsyncBisim a a (fun _ => Eq) := by
  intro i s₁ s₂ h
  have hsame : s₁ i = s₂ i := h
  constructor
  · -- none iff
    constructor
    · intro hnone
      have hmap := step_component_same a s₁ s₂ i hsame
      rw [hnone] at hmap
      cases hs2 : a.step s₂ i with
      | none => rfl
      | some s' =>
          simp [hs2] at hmap
    · intro hnone
      have hmap := step_component_same a s₂ s₁ i hsame.symm
      rw [hnone] at hmap
      cases hs1 : a.step s₁ i with
      | none => rfl
      | some s' =>
          simp [hs1] at hmap
  constructor
  · intro s' hs
    have hmap := step_component_same a s₁ s₂ i hsame
    rw [hs] at hmap
    cases hs2 : a.step s₂ i with
    | none => simp [hs2] at hmap
    | some s2' =>
        simp [hs2] at hmap
        exact ⟨s2', rfl, hmap⟩
  · intro s' hs
    have hmap := step_component_same a s₂ s₁ i hsame.symm
    rw [hs] at hmap
    cases hs1 : a.step s₁ i with
    | none => simp [hs1] at hmap
    | some s1' =>
        simp [hs1] at hmap
        exact ⟨s1', rfl, hmap.symm⟩

/-- 一步异步 bisimulation 保持关系。 -/
theorem AsyncBisim.step_preserves
    {a₁ a₂ : AsyncSystem S C Cmd Cap} {R : Nat → S → S → Prop}
    (h : AsyncBisim a₁ a₂ R)
    {s₁ s₂ : AState S} (hR : ∀ i, R i (s₁ i) (s₂ i)) (i : Nat)
    {s₁' : AState S} (hs : a₁.step s₁ i = some s₁') :
    ∃ s₂', a₂.step s₂ i = some s₂' ∧ ∀ j, R j (s₁' j) (s₂' j) := by
  obtain ⟨s₂', hs₂, hRi⟩ := (h i s₁ s₂ (hR i)).2.1 s₁' hs
  refine ⟨s₂', hs₂, ?_⟩
  intro j
  by_cases hji : j = i
  · subst hji
    exact hRi
  · rw [AsyncSystem.step_other a₁ s₁ s₁' i j hji hs,
        AsyncSystem.step_other a₂ s₂ s₂' i j hji hs₂]
    exact hR j

theorem AsyncSystem.runN_succ (a : AsyncSystem S C Cmd Cap) (sched : Nat → Nat)
    (n : Nat) (s : AState S) :
    a.runN sched (n + 1) s =
      match a.step s (sched n) with
      | none => s
      | some s' => a.runN sched n s' := rfl

/-- 按同一调度执行，异步 bisimulation 保持逐组件关系。 -/
theorem AsyncBisim.runN
    {a₁ a₂ : AsyncSystem S C Cmd Cap} {R : Nat → S → S → Prop} {sched : Nat → Nat}
    (h : AsyncBisim a₁ a₂ R) :
    ∀ n s₁ s₂, (∀ i, R i (s₁ i) (s₂ i)) →
      ∀ i, R i ((a₁.runN sched n s₁) i) ((a₂.runN sched n s₂) i) := by
  intro n
  induction n with
  | zero =>
      intro s₁ s₂ hR i
      exact hR i
  | succ n ih =>
      intro s₁ s₂ hR i
      let j := sched n
      cases hs : a₁.step s₁ j with
      | none =>
          have hnone := (h j s₁ s₂ (hR j)).1.mp hs
          rw [AsyncSystem.runN_succ, hs, AsyncSystem.runN_succ, hnone]
          simpa using hR i
      | some s₁' =>
          obtain ⟨s₂', hs₂, hR'⟩ := h.step_preserves hR j hs
          rw [AsyncSystem.runN_succ, hs, AsyncSystem.runN_succ, hs₂]
          simpa using ih s₁' s₂' hR' i


/-- 被选中时确实 enabled；这是强公平 liveness 的第二个前提。 -/
def EnabledWhenSelected (a : AsyncSystem S C Cmd Cap) (sched : Nat → Nat)
    (s : AState S) (i : Nat) : Prop :=
  ∀ n, sched n = i → a.enabled (a.runN sched n s) i

/-- 强公平 + 无限 enabled + 选中时 enabled ⇒ 某一步真正执行。 -/
theorem strong_fair_eventually_steps (a : AsyncSystem S C Cmd Cap)
    (sched : Nat → Nat) (s : AState S) (i : Nat)
    (hfair : StrongFair a sched s i)
    (henabled : ∀ n, ∃ k, a.enabled (a.runN sched (n + k) s) i)
    (hselected : EnabledWhenSelected a sched s i) :
    ∃ n, sched n = i ∧ (a.step (a.runN sched n s) i).isSome := by
  have hinf := strong_fair_selected a sched s i hfair henabled
  obtain ⟨n, hn⟩ := hinf 0
  refine ⟨n, by simpa using hn, ?_⟩
  obtain ⟨m, hm, ht⟩ := hselected n (by simpa using hn)
  cases htick : m.tick ((a.runN sched n s) i) with
  | none => simp [htick] at ht
  | some p =>
      simp [AsyncSystem.step, hm, htick]

/-! ## 共享状态的异步调度

`AsyncSystem` 假设每个组件有一份独立状态 `S`。编排的并行分支通常共享
workspace、artifact 和 run 状态，因此需要把状态拆成：

- `G`：共享全局状态（workflow、workspace、事件日志等）；
- `L`：每个组件的本地状态；
- `Cmd`：外部调度器给出的命令。

组件系统作用在 `G × L` 上；调度器只替换被选中组件的本地状态，全局状态可以
被该组件修改。这样既能表达共享 workspace，又能证明未被选中的分支本地状态不变。
-/

structure SharedAsyncSystem (G L C Cmd Cap : Type) where
  comp : Nat → Option (System (G × L) C Cmd Cap)

structure SharedState (G L : Type) where
  shared : G
  localState : Nat → L

/-- 用外部命令推进组件 `i`：读取共享状态与本地状态，提交后写回全局状态和 `i` 的本地状态。 -/
def SharedAsyncSystem.stepWith (a : SharedAsyncSystem G L C Cmd Cap)
    (s : SharedState G L) (i : Nat) (c : Cmd) : Option (SharedState G L) :=
  match a.comp i with
  | none => none
  | some m =>
      match m.current (s.shared, s.localState i) with
      | none => none
      | some κ =>
          match m.step (s.shared, s.localState i) κ c with
          | none => none
          | some ((g', l'), _) =>
              let p := m.commit (g', l') c
              some { shared := p.1, localState := fun j => if j = i then p.2 else s.localState j }

/-- 推进 `i` 不改变其他组件的本地状态；全局状态可能被共享修改。 -/
theorem SharedAsyncSystem.stepWith_local_other (a : SharedAsyncSystem G L C Cmd Cap)
    (s s' : SharedState G L) (i j : Nat) (c : Cmd)
    (hij : j ≠ i) (h : a.stepWith s i c = some s') :
    s'.localState j = s.localState j := by
  unfold SharedAsyncSystem.stepWith at h
  cases hc : a.comp i with
  | none => simp [hc] at h
  | some m =>
      cases hcur : m.current (s.shared, s.localState i) with
      | none => simp [hc, hcur] at h
      | some κ =>
          cases hstep : m.step (s.shared, s.localState i) κ c with
          | none => simp [hc, hcur, hstep] at h
          | some p =>
              obtain ⟨p', κ'⟩ := p
              simp [hc, hcur, hstep] at h
              subst h
              simp [hij]

/-- 外部命令调度：`(组件 id, 命令)` 列表。 -/
def SharedAsyncSystem.runWith (a : SharedAsyncSystem G L C Cmd Cap) :
    List (Nat × Cmd) → SharedState G L → SharedState G L
  | [], s => s
  | (i, c) :: rest, s =>
      match a.stepWith s i c with
      | none => s
      | some s' => a.runWith rest s'

/-- 没有被调度器选中的组件，本地状态保持不变。 -/
theorem SharedAsyncSystem.runWith_local_untouched
    (a : SharedAsyncSystem G L C Cmd Cap) (sched : List (Nat × Cmd))
    (s : SharedState G L) (i : Nat)
    (h : ∀ p ∈ sched, p.1 ≠ i) :
    (a.runWith sched s).localState i = s.localState i := by
  induction sched generalizing s with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨j, c⟩ := p
      simp at h
      unfold SharedAsyncSystem.runWith
      cases hs : a.stepWith s j c with
      | none => simp
      | some s' =>
          simp
          have hji : j ≠ i := h.1
          have hlocal : s'.localState i = s.localState i :=
            a.stepWith_local_other s s' j i c (Ne.symm hji) hs
          have hrest : ∀ p ∈ rest, p.1 ≠ i := by
            intro p hp
            exact h.2 p.1 p.2 hp
          exact (ih s' hrest).trans hlocal

/-- 成功的一步意味着组件存在、当前凭证存在，且 `step` 的前置条件成立。 -/
theorem SharedAsyncSystem.stepWith_guard (a : SharedAsyncSystem G L C Cmd Cap)
    (s s' : SharedState G L) (i : Nat) (c : Cmd)
    (h : a.stepWith s i c = some s') :
    ∃ (m : System (G × L) C Cmd Cap) (κ : Cap),
      a.comp i = some m ∧
      m.current (s.shared, s.localState i) = some κ ∧
      m.guard (s.shared, s.localState i) κ c := by
  unfold SharedAsyncSystem.stepWith at h
  cases hc : a.comp i with
  | none => simp [hc] at h
  | some m =>
      cases hcur : m.current (s.shared, s.localState i) with
      | none => simp [hc, hcur] at h
      | some κ =>
          cases hstep : m.step (s.shared, s.localState i) κ c with
          | none => simp [hc, hcur, hstep] at h
          | some p =>
              refine ⟨m, κ, rfl, hcur, ?_⟩
              exact m.step_guard (s.shared, s.localState i) κ c p.1 p.2 hstep

end Harness.Async
