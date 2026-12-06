import Harness.Calculus

/-!
# 组合算子：lockstep product

`System` 的组合先补一个最小但可证的算子：两个 System 同步推进。

- 任一侧 `tick` 停住，product 就停住；
- 两侧都成功时，命令、能力、后继状态成对组合；
- `halt` 取两侧的 conjunction。

真正的异步 interleaving 需要 scheduler/公平性，另见后续。
-/

namespace Harness.Composition

open Harness.Calculus

open Harness.Unified

def productGuard (m₁ : System S₁ C₁ Cmd₁ Cap₁) (m₂ : System S₂ C₂ Cmd₂ Cap₂)
    (p : S₁ × S₂) (k : Cap₁ × Cap₂) (c : Cmd₁ × Cmd₂) : Prop :=
  m₁.guard p.1 k.1 c.1 ∧ m₂.guard p.2 k.2 c.2

def productStep (m₁ : System S₁ C₁ Cmd₁ Cap₁) (m₂ : System S₂ C₂ Cmd₂ Cap₂)
    (p : S₁ × S₂) (k : Cap₁ × Cap₂) (c : Cmd₁ × Cmd₂) :
    Option ((S₁ × S₂) × (Cap₁ × Cap₂)) :=
  match m₁.step p.1 k.1 c.1, m₂.step p.2 k.2 c.2 with
  | some (s₁', k₁'), some (s₂', k₂') => some ((s₁', s₂'), (k₁', k₂'))
  | _, _ => none

theorem productStep_guard (m₁ : System S₁ C₁ Cmd₁ Cap₁)
    (m₂ : System S₂ C₂ Cmd₂ Cap₂)
    (p : S₁ × S₂) (k : Cap₁ × Cap₂) (c : Cmd₁ × Cmd₂)
    (p' : S₁ × S₂) (k' : Cap₁ × Cap₂)
    (h : productStep m₁ m₂ p k c = some (p', k')) :
    productGuard m₁ m₂ p k c := by
  unfold productStep at h
  unfold productGuard
  cases h1 : m₁.step p.1 k.1 c.1 with
  | none => simp [h1] at h
  | some x₁ =>
      obtain ⟨s₁', k₁'⟩ := x₁
      cases h2 : m₂.step p.2 k.2 c.2 with
      | none => simp [h1, h2] at h
      | some x₂ =>
          obtain ⟨s₂', k₂'⟩ := x₂
          exact ⟨m₁.step_guard p.1 k.1 c.1 s₁' k₁' h1,
                 m₂.step_guard p.2 k.2 c.2 s₂' k₂' h2⟩

/-- 同步积：两侧必须同时成功推进。 -/
def product (m₁ : System S₁ C₁ Cmd₁ Cap₁)
    (m₂ : System S₂ C₂ Cmd₂ Cap₂) :
    System (S₁ × S₂) (C₁ × C₂) (Cmd₁ × Cmd₂) (Cap₁ × Cap₂) where
  view p := (m₁.view p.1, m₂.view p.2)
  policy c := (m₁.policy c.1, m₂.policy c.2)
  current p :=
    match m₁.current p.1, m₂.current p.2 with
    | some k₁, some k₂ => some (k₁, k₂)
    | _, _ => none
  guard := productGuard m₁ m₂
  step := productStep m₁ m₂
  commit p c := (m₁.commit p.1 c.1, m₂.commit p.2 c.2)
  halt p c := m₁.halt p.1 c.1 || m₂.halt p.2 c.2
  step_guard := productStep_guard m₁ m₂

theorem product_halt (m₁ : System S₁ C₁ Cmd₁ Cap₁)
    (m₂ : System S₂ C₂ Cmd₂ Cap₂) (p : S₁ × S₂) (c : Cmd₁ × Cmd₂) :
    (product m₁ m₂).halt p c = (m₁.halt p.1 c.1 || m₂.halt p.2 c.2) := rfl


def syncProductStep (m₁ : System S₁ C₁ Cmd₁ Cap₁) (m₂ : System S₂ C₂ Cmd₂ Cap₂)
    (p : S₁ × S₂) (k : Cap₁ × Cap₂) (c : Cmd₁ × Cmd₂) :
    Option ((S₁ × S₂) × (Cap₁ × Cap₂)) :=
  if m₁.halt p.1 c.1 = m₂.halt p.2 c.2 then
    match m₁.step p.1 k.1 c.1, m₂.step p.2 k.2 c.2 with
    | some (s₁', k₁'), some (s₂', k₂') =>
        let p₁ := m₁.commit s₁' c.1
        let p₂ := m₂.commit s₂' c.2
        if m₁.halt p₁ c.1 = m₂.halt p₂ c.2 then
          some ((s₁', s₂'), (k₁', k₂'))
        else none
    | _, _ => none
  else none

theorem syncProductStep_fst (m₁ : System S₁ C₁ Cmd₁ Cap₁) (m₂ : System S₂ C₂ Cmd₂ Cap₂)
    (p : S₁ × S₂) (p' : S₁ × S₂) (k : Cap₁ × Cap₂) (k' : Cap₁ × Cap₂) (c : Cmd₁ × Cmd₂)
    (h : syncProductStep m₁ m₂ p k c = some (p', k')) :
    m₁.step p.1 k.1 c.1 = some (p'.1, k'.1) := by
  unfold syncProductStep at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · simp at h
        rw [← h.1, ← h.2]
        assumption
      · simp at h
    · simp at h
  · simp at h

theorem syncProductStep_snd (m₁ : System S₁ C₁ Cmd₁ Cap₁) (m₂ : System S₂ C₂ Cmd₂ Cap₂)
    (p : S₁ × S₂) (p' : S₁ × S₂) (k : Cap₁ × Cap₂) (k' : Cap₁ × Cap₂) (c : Cmd₁ × Cmd₂)
    (h : syncProductStep m₁ m₂ p k c = some (p', k')) :
    m₂.step p.2 k.2 c.2 = some (p'.2, k'.2) := by
  unfold syncProductStep at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · simp at h
        rw [← h.1, ← h.2]
        assumption
      · simp at h
    · simp at h
  · simp at h

noncomputable def syncProduct (m₁ : System S₁ C₁ Cmd₁ Cap₁)
    (m₂ : System S₂ C₂ Cmd₂ Cap₂) :
    System (S₁ × S₂) (C₁ × C₂) (Cmd₁ × Cmd₂) (Cap₁ × Cap₂) where
  view p := (m₁.view p.1, m₂.view p.2)
  policy c := (m₁.policy c.1, m₂.policy c.2)
  current p :=
    match m₁.current p.1, m₂.current p.2 with
    | some k₁, some k₂ => some (k₁, k₂)
    | _, _ => none
  guard := productGuard m₁ m₂
  step := syncProductStep m₁ m₂
  commit p c := (m₁.commit p.1 c.1, m₂.commit p.2 c.2)
  halt p c := m₁.halt p.1 c.1 && m₂.halt p.2 c.2
  step_guard := by
    intro s κ c s' κ' h
    have h1 := syncProductStep_fst m₁ m₂ s s' κ κ' c h
    have h2 := syncProductStep_snd m₁ m₂ s s' κ κ' c h
    exact ⟨m₁.step_guard s.1 κ.1 c.1 s'.1 κ'.1 h1,
           m₂.step_guard s.2 κ.2 c.2 s'.2 κ'.2 h2⟩


theorem syncProductStep_post_halt_eq (m₁ : System S₁ C₁ Cmd₁ Cap₁)
    (m₂ : System S₂ C₂ Cmd₂ Cap₂) (p p' : S₁ × S₂)
    (k k' : Cap₁ × Cap₂) (c : Cmd₁ × Cmd₂)
    (h : syncProductStep m₁ m₂ p k c = some (p', k')) :
    m₁.halt (m₁.commit p'.1 c.1) c.1 =
      m₂.halt (m₂.commit p'.2 c.2) c.2 := by
  unfold syncProductStep at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · simp at h
        rw [← h.1]
        assumption
      · simp at h
    · simp at h
  · simp at h

theorem syncProduct_tick_fst (m₁ : System S₁ C₁ Cmd₁ Cap₁) (m₂ : System S₂ C₂ Cmd₂ Cap₂)
    (p p' : S₁ × S₂) (c : Cmd₁ × Cmd₂)
    (h : (syncProduct m₁ m₂).tick p = some (p', c)) :
    m₁.tick p.1 = some (p'.1, c.1) := by
  unfold System.tick at h
  simp only [syncProduct] at h
  cases hc1 : m₁.current p.1 with
  | none => simp [hc1] at h
  | some k1 =>
      cases hc2 : m₂.current p.2 with
      | none => simp [hc1, hc2] at h
      | some k2 =>
          cases hs : syncProductStep m₁ m₂ p (k1, k2) (m₁.policy (m₁.view p.1), m₂.policy (m₂.view p.2)) with
          | none => simp [hc1, hc2, hs] at h
          | some x =>
              obtain ⟨p0, k0⟩ := x
              simp [hc1, hc2, hs] at h
              rw [← h.1, ← h.2]
              have hstep := syncProductStep_fst m₁ m₂ p p0 (k1, k2) k0
                (m₁.policy (m₁.view p.1), m₂.policy (m₂.view p.2)) hs
              simp [System.tick, hc1, hstep]

theorem syncProduct_tick_snd (m₁ : System S₁ C₁ Cmd₁ Cap₁) (m₂ : System S₂ C₂ Cmd₂ Cap₂)
    (p p' : S₁ × S₂) (c : Cmd₁ × Cmd₂)
    (h : (syncProduct m₁ m₂).tick p = some (p', c)) :
    m₂.tick p.2 = some (p'.2, c.2) := by
  unfold System.tick at h
  simp only [syncProduct] at h
  cases hc1 : m₁.current p.1 with
  | none => simp [hc1] at h
  | some k1 =>
      cases hc2 : m₂.current p.2 with
      | none => simp [hc1, hc2] at h
      | some k2 =>
          cases hs : syncProductStep m₁ m₂ p (k1, k2) (m₁.policy (m₁.view p.1), m₂.policy (m₂.view p.2)) with
          | none => simp [hc1, hc2, hs] at h
          | some x =>
              obtain ⟨p0, k0⟩ := x
              simp [hc1, hc2, hs] at h
              rw [← h.1, ← h.2]
              have hstep := syncProductStep_snd m₁ m₂ p p0 (k1, k2) k0
                (m₁.policy (m₁.view p.1), m₂.policy (m₂.view p.2)) hs
              simp [System.tick, hc2, hstep]


theorem syncProduct_tick_halt_eq (m₁ : System S₁ C₁ Cmd₁ Cap₁)
    (m₂ : System S₂ C₂ Cmd₂ Cap₂) (p p' : S₁ × S₂) (c : Cmd₁ × Cmd₂)
    (h : (syncProduct m₁ m₂).tick p = some (p', c)) :
    m₁.halt p'.1 c.1 = m₂.halt p'.2 c.2 := by
  unfold System.tick at h
  simp only [syncProduct] at h
  cases hc1 : m₁.current p.1 with
  | none => simp [hc1] at h
  | some k1 =>
      cases hc2 : m₂.current p.2 with
      | none => simp [hc1, hc2] at h
      | some k2 =>
          cases hs : syncProductStep m₁ m₂ p (k1, k2)
              (m₁.policy (m₁.view p.1), m₂.policy (m₂.view p.2)) with
          | none => simp [hc1, hc2, hs] at h
          | some x =>
              obtain ⟨p0, k0⟩ := x
              simp [hc1, hc2, hs] at h
              rw [← h.1, ← h.2]
              simpa using syncProductStep_post_halt_eq m₁ m₂ p p0 (k1, k2) k0
                (m₁.policy (m₁.view p.1), m₂.policy (m₂.view p.2)) hs


theorem syncProduct_halt_left_false (m₁ : System S₁ C₁ Cmd₁ Cap₁)
    (m₂ : System S₂ C₂ Cmd₂ Cap₂) (p : S₁ × S₂) (c : Cmd₁ × Cmd₂)
    (hhalt : (syncProduct m₁ m₂).halt p c = false)
    (heq : m₁.halt p.1 c.1 = m₂.halt p.2 c.2) :
    m₁.halt p.1 c.1 = false := by
  by_cases h1 : m₁.halt p.1 c.1 = true
  · have h2 : m₂.halt p.2 c.2 = true := by
      rw [← heq]
      exact h1
    have hp : (syncProduct m₁ m₂).halt p c = true := by
      simp [syncProduct, h1, h2]
    rw [hp] at hhalt
    cases hhalt
  · simpa using h1

theorem syncProduct_halt_right_false (m₁ : System S₁ C₁ Cmd₁ Cap₁)
    (m₂ : System S₂ C₂ Cmd₂ Cap₂) (p : S₁ × S₂) (c : Cmd₁ × Cmd₂)
    (hhalt : (syncProduct m₁ m₂).halt p c = false)
    (heq : m₁.halt p.1 c.1 = m₂.halt p.2 c.2) :
    m₂.halt p.2 c.2 = false := by
  by_cases h2 : m₂.halt p.2 c.2 = true
  · have h1 : m₁.halt p.1 c.1 = true := by
      rw [heq]
      exact h2
    have hp : (syncProduct m₁ m₂).halt p c = true := by
      simp [syncProduct, h1, h2]
    rw [hp] at hhalt
    cases hhalt
  · simpa using h2

theorem syncProduct_halt_left_true (m₁ : System S₁ C₁ Cmd₁ Cap₁)
    (m₂ : System S₂ C₂ Cmd₂ Cap₂) (p : S₁ × S₂) (c : Cmd₁ × Cmd₂)
    (hhalt : (syncProduct m₁ m₂).halt p c = true) :
    m₁.halt p.1 c.1 = true := by
  have hb : m₁.halt p.1 c.1 = true ∧ m₂.halt p.2 c.2 = true := by
    simpa [syncProduct, Bool.and_eq_true] using hhalt
  exact hb.1

theorem syncProduct_halt_right_true (m₁ : System S₁ C₁ Cmd₁ Cap₁)
    (m₂ : System S₂ C₂ Cmd₂ Cap₂) (p : S₁ × S₂) (c : Cmd₁ × Cmd₂)
    (hhalt : (syncProduct m₁ m₂).halt p c = true) :
    m₂.halt p.2 c.2 = true := by
  have hb : m₁.halt p.1 c.1 = true ∧ m₂.halt p.2 c.2 = true := by
    simpa [syncProduct, Bool.and_eq_true] using hhalt
  exact hb.2

theorem syncProduct_trace_fst (m₁ : System S₁ C₁ Cmd₁ Cap₁)
    (m₂ : System S₂ C₂ Cmd₂ Cap₂) (p p' : S₁ × S₂)
    (tr : List (Cmd₁ × Cmd₂))
    (h : Trace (syncProduct m₁ m₂) p tr p') :
    Trace m₁ p.1 (tr.map Prod.fst) p'.1 := by
  induction h with
  | nil => exact Trace.nil _
  | step ht hhalt hrest ih =>
      exact Trace.step
        (syncProduct_tick_fst m₁ m₂ _ _ _ ht)
        (syncProduct_halt_left_false m₁ m₂ _ _ hhalt (syncProduct_tick_halt_eq m₁ m₂ _ _ _ ht))
        ih
  | halt ht hhalt =>
      exact Trace.halt
        (syncProduct_tick_fst m₁ m₂ _ _ _ ht)
        (syncProduct_halt_left_true m₁ m₂ _ _ hhalt)

theorem syncProduct_trace_snd (m₁ : System S₁ C₁ Cmd₁ Cap₁)
    (m₂ : System S₂ C₂ Cmd₂ Cap₂) (p p' : S₁ × S₂)
    (tr : List (Cmd₁ × Cmd₂))
    (h : Trace (syncProduct m₁ m₂) p tr p') :
    Trace m₂ p.2 (tr.map Prod.snd) p'.2 := by
  induction h with
  | nil => exact Trace.nil _
  | step ht hhalt hrest ih =>
      exact Trace.step
        (syncProduct_tick_snd m₁ m₂ _ _ _ ht)
        (syncProduct_halt_right_false m₁ m₂ _ _ hhalt (syncProduct_tick_halt_eq m₁ m₂ _ _ _ ht))
        ih
  | halt ht hhalt =>
      exact Trace.halt
        (syncProduct_tick_snd m₁ m₂ _ _ _ ht)
        (syncProduct_halt_right_true m₁ m₂ _ _ hhalt)

end Harness.Composition
