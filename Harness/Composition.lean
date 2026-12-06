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


end Harness.Composition
