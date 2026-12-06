import Harness.Refinement
import Harness.Persistence

/-!
# 实现到抽象的 refinement 接口

这里不抽取 Rust/TS 代码；只把「实现系统 → 抽象 System」的关系写成可组合的
refinement，并给出两个已证实例：

- `Machine` → `machineToSystem`；
- board 的 claim → Task 的 claim。
-/

namespace Harness.Implementation

open Harness.Unified
open Harness.Calculus
open Harness.Persistence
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


/-- trace 级 refinement：实现系统的每条 trace 都是规格系统的 trace。 -/
def TraceRefines (impl spec : System S C Cmd Cap) : Prop :=
  ∀ s tr s', Trace impl s tr s' → Trace spec s tr s'

theorem traceRefines_refl (m : System S C Cmd Cap) : TraceRefines m m := by
  intro s tr s' h
  exact h

theorem traceRefines_trans {m₁ m₂ m₃ : System S C Cmd Cap}
    (h₁ : TraceRefines m₁ m₂) (h₂ : TraceRefines m₂ m₃) : TraceRefines m₁ m₃ := by
  intro s tr s' h
  exact h₂ s tr s' (h₁ s tr s' h)

/-- action-log 级 refinement：相同命令序列产生相同最终状态。 -/
def ActionRefines (impl spec : System S C Cmd Cap) : Prop :=
  ∀ s cmds, actionLog impl s cmds = actionLog spec s cmds

theorem actionRefines_refl (m : System S C Cmd Cap) : ActionRefines m m := by
  intro s cmds
  rfl

theorem actionRefines_trans {m₁ m₂ m₃ : System S C Cmd Cap}
    (h₁ : ActionRefines m₁ m₂) (h₂ : ActionRefines m₂ m₃) : ActionRefines m₁ m₃ := by
  intro s cmds
  rw [h₁, h₂]


/-- 同一起点、同一 trace、同一终点 ⇒ 两个系统的 action-log replay 相同。 -/
theorem actionLog_eq_of_trace_eq {m₁ m₂ : System S C Cmd Cap}
    {s s₁ s₂ : S} {tr : List Cmd}
    (h₁ : Trace m₁ s tr s₁) (h₂ : Trace m₂ s tr s₂) (hs : s₁ = s₂) :
    actionLog m₁ s tr = actionLog m₂ s tr := by
  rw [Trace.actionLog_eq m₁ h₁, Trace.actionLog_eq m₂ h₂, hs]


/-- 关系参数化的 trace refinement。 -/
def TraceRefinesFrom (impl spec : System S C Cmd Cap) (R : S → S → Prop) : Prop :=
  ∀ s₁ s₂, R s₁ s₂ → ∀ tr s₁', Trace impl s₁ tr s₁' →
    ∃ s₂', Trace spec s₂ tr s₂'

/-- Bisimulation 蕴含关系参数化的 trace refinement。 -/
theorem bisim_traceRefinesFrom {impl spec : System S C Cmd Cap}
    {R : S → S → Prop} (h : Bisim impl spec R) :
    TraceRefinesFrom impl spec R := by
  intro s₁ s₂ hr tr s₁' htr
  exact h.trace_left htr s₂ hr


theorem bisim_traceRefinesFrom_both {impl spec : System S C Cmd Cap}
    {R : S → S → Prop} (h : Bisim impl spec R) :
    TraceRefinesFrom impl spec R ∧
      TraceRefinesFrom spec impl (fun a b => R b a) := by
  constructor
  · exact bisim_traceRefinesFrom h
  · intro s₂ s₁ hr tr s₂' htr
    obtain ⟨s₁', h₁, _⟩ := h.trace_right_rel htr s₁ hr
    exact ⟨s₁', h₁⟩



theorem traceRefinesFrom_refl (m : System S C Cmd Cap) :
    TraceRefinesFrom m m Eq := by
  intro s s2 h tr s' htr
  subst h
  exact ⟨s', htr⟩

theorem traceRefinesFrom_trans_eq {m₁ m₂ m₃ : System S C Cmd Cap}
    (h₁ : TraceRefinesFrom m₁ m₂ Eq)
    (h₂ : TraceRefinesFrom m₂ m₃ Eq) :
    TraceRefinesFrom m₁ m₃ Eq := by
  intro s s3 h tr s' htr
  subst h
  obtain ⟨s₂, htr₂⟩ := h₁ s s rfl tr s' htr
  obtain ⟨s₃, htr₃⟩ := h₂ s s rfl tr s₂ htr₂
  exact ⟨s₃, htr₃⟩


/-- 关系的复合。 -/
def RelComp (R₁ R₂ : S → S → Prop) : S → S → Prop :=
  fun a c => ∃ b, R₁ a b ∧ R₂ b c

theorem traceRefinesFrom_trans {m₁ m₂ m₃ : System S C Cmd Cap}
    {R₁ R₂ : S → S → Prop}
    (h₁ : TraceRefinesFrom m₁ m₂ R₁)
    (h₂ : TraceRefinesFrom m₂ m₃ R₂) :
    TraceRefinesFrom m₁ m₃ (RelComp R₁ R₂) := by
  intro s₁ s₃ h13 tr s₁' htr
  obtain ⟨s₂, h12, h23⟩ := h13
  obtain ⟨s₂', htr₂⟩ := h₁ s₁ s₂ h12 tr s₁' htr
  obtain ⟨s₃', htr₃⟩ := h₂ s₂ s₃ h23 tr s₂' htr₂
  exact ⟨s₃', htr₃⟩

end Harness.Implementation
