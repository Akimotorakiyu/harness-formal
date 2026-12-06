import Harness.Unified

/-!
# 统一理论的基础语义：trace、bisimulation、refinement、invariant、liveness

`Harness/Unified.lean` 给出 `System` 的形状。本文件补它的语义层：

- `Trace`：从某个状态出发的可观察命令序列；
- `Traces` / `Refines`：行为细化；
- `Bisim`：两个 System 在关系 `R` 下逐步匹配；
- `Invariant`：所有可达状态保持的性质；
- `Eventually` / `Always` / `LeadsTo`：最基本的时间性质；
- `CapabilityOrder`：能力衰减的偏序骨架。

不包含：概率、真实并发、异步 fiber、外部 I/O 语义。
-/

namespace Harness.Calculus

open Harness.Unified

/-! ## 1. Trace 语义 -/

inductive Trace (m : System S C Cmd Cap) : S → List Cmd → S → Prop where
  | nil (s : S) : Trace m s [] s
  | step {s s' : S} {c : Cmd} {rest : List Cmd} {s'' : S} :
      m.tick s = some (s', c) →
      m.halt s' c = false →
      Trace m s' rest s'' →
      Trace m s (c :: rest) s''
  | halt {s s' : S} {c : Cmd} :
      m.tick s = some (s', c) →
      m.halt s' c = true →
      Trace m s [c] s'

def Traces (m : System S C Cmd Cap) (s : S) : List Cmd → Prop :=
  fun tr => ∃ s', Trace m s tr s'

/-- 从各自初始状态出发，`impl` 的每条 trace 都是 `spec` 的 trace。 -/
def RefinesFrom (impl spec : System S C Cmd Cap) (s_impl s_spec : S) : Prop :=
  ∀ tr, Traces impl s_impl tr → Traces spec s_spec tr

/-- 同一初始状态下的 refinement。 -/
def Refines (impl spec : System S C Cmd Cap) (s : S) : Prop :=
  RefinesFrom impl spec s s

theorem refines_refl (m : System S C Cmd Cap) (s : S) : Refines m m s := by
  intro tr h
  exact h

theorem refines_trans {m₁ m₂ m₃ : System S C Cmd Cap} {s : S}
    (h₁ : Refines m₁ m₂ s) (h₂ : Refines m₂ m₃ s) : Refines m₁ m₃ s := by
  intro tr h
  exact h₂ tr (h₁ tr h)

theorem Trace.nil_traces (m : System S C Cmd Cap) (s : S) :
    Traces m s [] := ⟨s, Trace.nil s⟩


/-- trace 的执行步数与 `run` 一致：trace 长度 n 时，run n 到达同一状态。 -/
theorem Trace.run_eq {m : System S C Cmd Cap} {s s' : S} {tr : List Cmd}
    (h : Trace m s tr s') :
    ∃ n, n = tr.length ∧ m.run n s = s' := by
  induction h with
  | nil =>
      exact ⟨0, rfl, rfl⟩
  | step ht hhalt hrest ih =>
      obtain ⟨n, hn, hrun⟩ := ih
      refine ⟨n + 1, ?_, ?_⟩
      · simp [hn, List.length_cons]
      · rw [System.run_succ, ht]
        simp [hhalt, hrun]
  | halt ht hhalt =>
      refine ⟨1, rfl, ?_⟩
      rw [System.run_succ, ht]
      simp [hhalt]

/-- `run n` 产生一条长度不超过 n 的 trace，到达其最终状态。 -/
theorem run_trace (m : System S C Cmd Cap) :
    ∀ n s, ∃ tr s', Trace m s tr s' ∧ tr.length ≤ n := by
  intro n
  induction n with
  | zero =>
      intro s
      exact ⟨[], s, Trace.nil s, by simp⟩
  | succ n ih =>
      intro s
      cases ht : m.tick s with
      | none =>
          exact ⟨[], s, Trace.nil s, by simp⟩
      | some p =>
          obtain ⟨s', c⟩ := p
          by_cases hhalt : m.halt s' c
          · exact ⟨[c], s', Trace.halt ht hhalt, by simp⟩
          · have hfalse : m.halt s' c = false := by simpa using hhalt
            obtain ⟨tr, s'', htr, hlen⟩ := ih s'
            refine ⟨c :: tr, s'', Trace.step ht hfalse htr, ?_⟩
            simp [hlen]


/-! ## 2. Bisimulation -/

/-- 同一状态/命令/能力类型下的 bisimulation。 -/
def Bisim (m₁ m₂ : System S C Cmd Cap) (R : S → S → Prop) : Prop :=
  ∀ s₁ s₂, R s₁ s₂ →
    (m₁.tick s₁ = none ↔ m₂.tick s₂ = none) ∧
    (∀ s₁' c, m₁.tick s₁ = some (s₁', c) →
      ∃ s₂', m₂.tick s₂ = some (s₂', c) ∧ R s₁' s₂' ∧
        m₁.halt s₁' c = m₂.halt s₂' c) ∧
    (∀ s₂' c, m₂.tick s₂ = some (s₂', c) →
      ∃ s₁', m₁.tick s₁ = some (s₁', c) ∧ R s₁' s₂' ∧
        m₁.halt s₁' c = m₂.halt s₂' c)

theorem Bisim.refl (m : System S C Cmd Cap) : Bisim m m Eq := by
  intro s₁ s₂ h
  subst h
  constructor
  · rfl
  constructor
  · intro s' c ht
    exact ⟨s', ht, rfl, rfl⟩
  · intro s' c ht
    exact ⟨s', ht, rfl, rfl⟩


/-- 左侧 trace 可以逐步被右侧模拟，命令序列相同。 -/
theorem Bisim.trace_left {m₁ m₂ : System S C Cmd Cap} {R : S → S → Prop}
    (h : Bisim m₁ m₂ R) {s₁ s₁' : S} {tr : List Cmd}
    (htr : Trace m₁ s₁ tr s₁') :
    ∀ s₂, R s₁ s₂ → ∃ s₂', Trace m₂ s₂ tr s₂' := by
  induction htr with
  | nil s =>
      intro s₂ _
      exact ⟨s₂, Trace.nil s₂⟩
  | step ht hhalt hrest ih =>
      rename_i s0 s0' c0 rest s0''
      intro s₂ hr
      obtain ⟨s₂', ht₂, hr', hh⟩ := (h s0 s₂ hr).2.1 s0' c0 ht
      have hhalt₂ : m₂.halt s₂' c0 = false := by
        rw [← hh]
        exact hhalt
      obtain ⟨s₂'', htr₂⟩ := ih s₂' hr'
      exact ⟨s₂'', Trace.step ht₂ hhalt₂ htr₂⟩
  | halt ht hhalt =>
      rename_i s0 s0' c0
      intro s₂ hr
      obtain ⟨s₂', ht₂, _, hh⟩ := (h s0 s₂ hr).2.1 s0' c0 ht
      exact ⟨s₂', Trace.halt ht₂ (by rw [← hh]; exact hhalt)⟩


/-- 左侧 trace 被模拟，且最终状态仍满足 `R`。 -/
theorem Bisim.trace_left_rel {m₁ m₂ : System S C Cmd Cap} {R : S → S → Prop}
    (h : Bisim m₁ m₂ R) {s₁ s₁' : S} {tr : List Cmd}
    (htr : Trace m₁ s₁ tr s₁') :
    ∀ s₂, R s₁ s₂ → ∃ s₂', Trace m₂ s₂ tr s₂' ∧ R s₁' s₂' := by
  induction htr with
  | nil s =>
      intro s₂ hr
      exact ⟨s₂, Trace.nil s₂, hr⟩
  | step ht hhalt hrest ih =>
      rename_i s0 s0' c0 rest s0''
      intro s₂ hr
      obtain ⟨s₂', ht₂, hr', hh⟩ := (h s0 s₂ hr).2.1 s0' c0 ht
      have hhalt₂ : m₂.halt s₂' c0 = false := by
        rw [← hh]
        exact hhalt
      obtain ⟨s₂'', htr₂, hr''⟩ := ih s₂' hr'
      exact ⟨s₂'', Trace.step ht₂ hhalt₂ htr₂, hr''⟩
  | halt ht hhalt =>
      rename_i s0 s0' c0
      intro s₂ hr
      obtain ⟨s₂', ht₂, hr', hh⟩ := (h s0 s₂ hr).2.1 s0' c0 ht
      exact ⟨s₂', Trace.halt ht₂ (by rw [← hh]; exact hhalt), hr'⟩

/-- 右侧 trace 被模拟，且最终状态仍满足 `R`。 -/
theorem Bisim.trace_right_rel {m₁ m₂ : System S C Cmd Cap} {R : S → S → Prop}
    (h : Bisim m₁ m₂ R) {s₂ s₂' : S} {tr : List Cmd}
    (htr : Trace m₂ s₂ tr s₂') :
    ∀ s₁, R s₁ s₂ → ∃ s₁', Trace m₁ s₁ tr s₁' ∧ R s₁' s₂' := by
  induction htr with
  | nil s =>
      intro s₁ hr
      exact ⟨s₁, Trace.nil s₁, hr⟩
  | step ht hhalt hrest ih =>
      rename_i s0 s0' c0 rest s0''
      intro s₁ hr
      obtain ⟨s₁', ht₁, hr', hh⟩ := (h s₁ s0 hr).2.2 s0' c0 ht
      have hhalt₁ : m₁.halt s₁' c0 = false := by
        rw [hh]
        exact hhalt
      obtain ⟨s₁'', htr₁, hr''⟩ := ih s₁' hr'
      exact ⟨s₁'', Trace.step ht₁ hhalt₁ htr₁, hr''⟩
  | halt ht hhalt =>
      rename_i s0 s0' c0
      intro s₁ hr
      obtain ⟨s₁', ht₁, hr', hh⟩ := (h s₁ s0 hr).2.2 s0' c0 ht
      exact ⟨s₁', Trace.halt ht₁ (by rw [hh]; exact hhalt), hr'⟩

/-- Bisimulation 给出双向 trace 包含。 -/
theorem bisim_refines_both {m₁ m₂ : System S C Cmd Cap} {R : S → S → Prop}
    (h : Bisim m₁ m₂ R) {s₁ s₂ : S} (hr : R s₁ s₂) :
    RefinesFrom m₁ m₂ s₁ s₂ ∧ RefinesFrom m₂ m₁ s₂ s₁ := by
  constructor
  · intro tr htr
    obtain ⟨s₁', htr'⟩ := htr
    obtain ⟨s₂', htr₂⟩ := h.trace_left htr' s₂ hr
    exact ⟨s₂', htr₂⟩
  · have hsym : Bisim m₂ m₁ (fun a b => R b a) := by
      intro a b hba
      have hm := h b a hba
      constructor
      · exact hm.1.symm
      constructor
      · intro a' c ha'
        obtain ⟨b', hb', hba', hh⟩ := hm.2.2 a' c ha'
        exact ⟨b', hb', hba', hh.symm⟩
      · intro b' c hb'
        obtain ⟨a', ha', hba', hh⟩ := hm.2.1 b' c hb'
        exact ⟨a', ha', hba', hh.symm⟩
    intro tr htr
    obtain ⟨s₂', htr'⟩ := htr
    obtain ⟨s₁', htr₂⟩ := hsym.trace_left htr' s₁ hr
    exact ⟨s₁', htr₂⟩


/-- 关系的复合：`a` 经中间状态到 `c`。 -/
def RComp {S : Type} (R₁₂ R₂₃ : S → S → Prop) : S → S → Prop :=
  fun a c => ∃ b, R₁₂ a b ∧ R₂₃ b c

/-- Bisimulation 对关系复合封闭。 -/
theorem Bisim.trans {m₁ m₂ m₃ : System S C Cmd Cap}
    {R₁₂ R₂₃ : S → S → Prop}
    (h₁₂ : Bisim m₁ m₂ R₁₂) (h₂₃ : Bisim m₂ m₃ R₂₃) :
    Bisim m₁ m₃ (RComp R₁₂ R₂₃) := by
  intro s₁ s₃ h
  obtain ⟨s₂, h₁₂s, h₂₃s⟩ := h
  constructor
  · exact (h₁₂ s₁ s₂ h₁₂s).1.trans (h₂₃ s₂ s₃ h₂₃s).1
  constructor
  · intro s₁' c ht
    obtain ⟨s₂', ht₂, h₁₂', hh₁⟩ := (h₁₂ s₁ s₂ h₁₂s).2.1 s₁' c ht
    obtain ⟨s₃', ht₃, h₂₃', hh₂⟩ := (h₂₃ s₂ s₃ h₂₃s).2.1 s₂' c ht₂
    exact ⟨s₃', ht₃, ⟨s₂', h₁₂', h₂₃'⟩, hh₁.trans hh₂⟩
  · intro s₃' c ht
    obtain ⟨s₂', ht₂, h₂₃', hh₂⟩ := (h₂₃ s₂ s₃ h₂₃s).2.2 s₃' c ht
    obtain ⟨s₁', ht₁, h₁₂', hh₁⟩ := (h₁₂ s₁ s₂ h₁₂s).2.2 s₂' c ht₂
    exact ⟨s₁', ht₁, ⟨s₂', h₁₂', h₂₃'⟩, hh₁.trans hh₂⟩

/-! ## 3. 通用不变量 -/

def Invariant (m : System S C Cmd Cap) (P : S → Prop) : Prop :=
  ∀ n s, P s → P (m.run n s)

def StepPreserves (m : System S C Cmd Cap) (P : S → Prop) : Prop :=
  ∀ s s' c, m.tick s = some (s', c) → P s → P s'

theorem invariant_of_step_preserves (m : System S C Cmd Cap) (P : S → Prop)
    (h : StepPreserves m P) : Invariant m P := by
  intro n s hs
  induction n generalizing s with
  | zero => simpa using hs
  | succ n ih =>
      rw [System.run_succ]
      cases ht : m.tick s with
      | none => simpa [ht] using hs
      | some p =>
          obtain ⟨s', c⟩ := p
          by_cases hh : m.halt s' c
          · simpa [ht, hh] using h s s' c ht hs
          · simpa [ht, hh] using ih s' (h s s' c ht hs)

/-! ## 4. 基本时间性质 -/

def Eventually (m : System S C Cmd Cap) (s : S) (P : S → Prop) : Prop :=
  ∃ n, P (m.run n s)

def Always (m : System S C Cmd Cap) (s : S) (P : S → Prop) : Prop :=
  ∀ n, P (m.run n s)

def LeadsTo (m : System S C Cmd Cap) (s : S) (P Q : S → Prop) : Prop :=
  ∀ n, P (m.run n s) → ∃ k, Q (m.run (n + k) s)

theorem Eventually.mono {m : System S C Cmd Cap} {s : S} {P Q : S → Prop}
    (h : Eventually m s P) (hPQ : ∀ x, P x → Q x) : Eventually m s Q := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, hPQ _ hn⟩

theorem Always.mono {m : System S C Cmd Cap} {s : S} {P Q : S → Prop}
    (h : Always m s P) (hPQ : ∀ x, P x → Q x) : Always m s Q := by
  intro n
  exact hPQ _ (h n)

theorem LeadsTo.trans {m : System S C Cmd Cap} {s : S} {P Q R : S → Prop}
    (h₁ : LeadsTo m s P Q) (h₂ : LeadsTo m s Q R) : LeadsTo m s P R := by
  intro n hn
  obtain ⟨k₁, hk₁⟩ := h₁ n hn
  obtain ⟨k₂, hk₂⟩ := h₂ (n + k₁) hk₁
  refine ⟨k₁ + k₂, ?_⟩
  have hsum : n + (k₁ + k₂) = (n + k₁) + k₂ := by omega
  rw [hsum]
  exact hk₂

/-! ## 5. 能力偏序骨架 -/

structure CapabilityOrder (Cap : Type) where
  le : Cap → Cap → Prop
  refl : ∀ c, le c c
  trans : ∀ a b c, le a b → le b c → le a c

theorem CapabilityOrder.le_refl (o : CapabilityOrder Cap) (c : Cap) : o.le c c :=
  o.refl c

theorem CapabilityOrder.le_trans (o : CapabilityOrder Cap) {a b c : Cap}
    (hab : o.le a b) (hbc : o.le b c) : o.le a c :=
  o.trans a b c hab hbc

/-- 子能力不得超过父能力。 -/
def Attenuates (o : CapabilityOrder Cap) (child parent : Cap) : Prop :=
  o.le child parent

theorem attenuates_refl (o : CapabilityOrder Cap) (c : Cap) : Attenuates o c c :=
  o.refl c

theorem attenuates_trans (o : CapabilityOrder Cap) {a b c : Cap}
    (hab : Attenuates o a b) (hbc : Attenuates o b c) : Attenuates o a c :=
  o.trans a b c hab hbc

/-- 用父能力上限约束一个 System：step 只在能力仍 attenuate 父能力时执行。 -/
noncomputable def capGuardedSystem (m : System S C Cmd Cap) (o : CapabilityOrder Cap)
    (parent : Cap) : System S C Cmd Cap where
  view := m.view
  policy := m.policy
  current := m.current
  guard s κ c := m.guard s κ c ∧ Attenuates o κ parent
  step s κ c := by
    classical
    exact if Attenuates o κ parent then m.step s κ c else none
  commit := m.commit
  halt := m.halt
  step_guard := by
    classical
    intro s κ c s' κ' h
    by_cases hatt : Attenuates o κ parent
    · simp [hatt] at h
      exact ⟨m.step_guard s κ c s' κ' h, hatt⟩
    · simp [hatt] at h

theorem capGuarded_step_attenuates (m : System S C Cmd Cap) (o : CapabilityOrder Cap)
    (parent : Cap) (s : S) (κ : Cap) (c : Cmd) (s' : S) (κ' : Cap)
    (h : (capGuardedSystem m o parent).step s κ c = some (s', κ')) :
    Attenuates o κ parent := by
  classical
  unfold capGuardedSystem at h
  by_cases hatt : Attenuates o κ parent
  · exact hatt
  · simp [hatt] at h


end Harness.Calculus
