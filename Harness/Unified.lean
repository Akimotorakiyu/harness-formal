import Harness.Framework
import Harness.Orchestration

/-!
# 统一的 Agent / Orchestrator System

把单 agent 与编排统一成同一个守卫式、带线性凭证的状态机：

```text
System (S C Cmd Cap)
  view   : S → C
  policy : C → Cmd
  current: S → Option Cap
  guard  : S → Cap → Cmd → Prop
  step   : S → Cap → Cmd → Option (S × Cap)
  commit : S → Cmd → S
  halt   : S → Cmd → Bool
```

- 单 agent：`Cap` 是隐式 turn token，`Cmd` 是工具调用。
- 编排：`Cap` 是 dispatch/lease/parent-run，`Cmd` 是 spawn/claim/complete/cancel。

本文件证明统一回路的基本定理，并给出 `Machine`（单 agent）与 `Task`（编排单元）
两个实例。
-/

namespace Harness.Unified

open Classical
open Harness
open Harness.Orchestration (AgentId TaskState)

abbrev OTask := Harness.Orchestration.Task

structure System (S C Cmd Cap : Type) where
  view : S → C
  policy : C → Cmd
  current : S → Option Cap
  guard : S → Cap → Cmd → Prop
  step : S → Cap → Cmd → Option (S × Cap)
  commit : S → Cmd → S
  halt : S → Cmd → Bool
  /-- `step` 成功时 `guard` 必须成立。 -/
  step_guard : ∀ s κ c s' κ', step s κ c = some (s', κ') → guard s κ c

/-- 一次 tick：取当前凭证、决策、执行、提交。没有凭证或 guard 失败则停。 -/
def System.tick (m : System S C Cmd Cap) (s : S) : Option (S × Cmd) :=
  match m.current s with
  | none => none
  | some κ =>
      let c := m.policy (m.view s)
      match m.step s κ c with
      | none => none
      | some (s', _) => some (m.commit s' c, c)

/-- fuel 驱动的统一回路。 -/
def System.run (m : System S C Cmd Cap) : Nat → S → S
  | 0, s => s
  | n + 1, s =>
      match m.tick s with
      | none => s
      | some (s', c) => if m.halt s' c then s' else m.run n s'

@[simp] theorem run_zero (m : System S C Cmd Cap) (s : S) : m.run 0 s = s := rfl

/-- 没有当前凭证时，一步停住。 -/
theorem run_stuck_no_cap (m : System S C Cmd Cap) (n : Nat) (s : S)
    (h : m.current s = none) : m.run (n + 1) s = s := by
  simp [System.run, System.tick, h]

/-- guard 失败时，一步停住。 -/
theorem run_stuck_guard (m : System S C Cmd Cap) (n : Nat) (s : S) (κ : Cap)
    (hc : m.current s = some κ)
    (hstep : m.step s κ (m.policy (m.view s)) = none) :
    m.run (n + 1) s = s := by
  simp [System.run, System.tick, hc, hstep]

/-- 一步 halt 后不再继续。 -/
theorem run_halted (m : System S C Cmd Cap) (n : Nat) (s : S) (s' : S) (c : Cmd)
    (htick : m.tick s = some (s', c)) (hhalt : m.halt s' c = true) :
    m.run (n + 1) s = s' := by
  simp [System.run, htick, hhalt]

/-- `step` 成功蕴含 guard：统一层的线性/守卫律。 -/
theorem step_implies_guard (m : System S C Cmd Cap) (s : S) (κ : Cap) (c : Cmd)
    (s' : S) (κ' : Cap) (h : m.step s κ c = some (s', κ')) :
    m.guard s κ c :=
  m.step_guard s κ c s' κ' h

/-! ## 实例 1：单 agent `Machine` -/

open Harness

/-- 把单 agent 回路嵌入统一 System：`Cap = Unit`，`Cmd = A`，`commit = id`。 -/
def machineToSystem (m : Machine S C A) : System S C A Unit where
  view s := m.view (m.adopt s)
  policy := m.policy
  current _ := some ()
  guard _ _ _ := True
  step s _ a := some (m.step (m.adopt s) a, ())
  commit s _ := s
  halt := m.halt
  step_guard := by intro s κ c s' κ' h; trivial

/-- 单 agent 的 `Machine.run` 与统一 `System.run` 完全一致（fuel 相同）。 -/
theorem Machine.run_eq_system (m : Machine S C A) :
    ∀ (n : Nat) (s : S), m.run n s = (machineToSystem m).run n s
  | 0, s => rfl
  | n + 1, s => by
      simp [Machine.run, System.run, System.tick, machineToSystem, Machine.tick]
      by_cases h : m.halt (m.step (m.adopt s) (m.policy (m.view (m.adopt s))))
          (m.policy (m.view (m.adopt s))) = true
      · simp [h]
      · simp [h, machineToSystem, Machine.run_eq_system m n]

/-! ## 实例 2：编排单元 `OTask` -/

inductive OTaskCmd where
  | claim (a : AgentId)
  | complete (a : AgentId) (epoch token : Nat) (ok : Bool)
  | expire
  deriving Repr

/-- 单任务状态机：`Cap = Unit`，`commit = id`；编排的凭证由 `OTask` 自身携带。 -/
noncomputable def taskStep (t : OTask) (_ : Unit) (c : OTaskCmd) : Option (OTask × Unit) :=
  match c with
  | .claim a =>
      if h : t.canClaim a then some (t.claim a h, ()) else none
  | .complete a epoch token ok =>
      match t.complete a epoch token ok with
      | some t' => some (t', ())
      | none => none
  | .expire => some (t.expire, ())

def taskGuard (t : OTask) (_ : Unit) (c : OTaskCmd) : Prop :=
  match c with
  | .claim a => t.canClaim a
  | .complete a epoch token ok => t.complete a epoch token ok ≠ none
  | .expire => True

theorem taskStep_guard : ∀ (t : OTask) (κ : Unit) (c : OTaskCmd) (t' : OTask) (κ' : Unit),
    taskStep t κ c = some (t', κ') → taskGuard t κ c := by
  intro t κ c t' κ' h
  cases c with
  | claim a =>
      by_cases hc : t.canClaim a
      · simpa [taskGuard] using hc
      · simp [taskStep, hc] at h
  | complete a epoch token ok =>
      by_cases hc : t.complete a epoch token ok = none
      · simp [taskStep, hc] at h
      · simpa [taskGuard] using hc
  | expire => trivial

/-- 编排单元也满足统一 System 契约。 -/
noncomputable def taskSystem : System OTask Unit OTaskCmd Unit where
  view _ := ()
  policy _ := .expire
  current _ := some ()
  guard := taskGuard
  step := taskStep
  commit s _ := s
  halt t _ := t.state = .completed ∨ t.state = .failed ∨ t.state = .blocked
  step_guard := taskStep_guard

theorem task_claim_step (t : OTask) (a : AgentId) (h : t.canClaim a) :
    taskStep t () (.claim a) = some (t.claim a h, ()) := by
  simp [taskStep, h]

theorem task_stale_complete_none (t : OTask) (a : AgentId) (epoch token : Nat) (ok : Bool)
    (h : t.complete a epoch token ok = none) :
    taskStep t () (.complete a epoch token ok) = none := by
  simp [taskStep, h]

theorem task_expire_step (t : OTask) :
    taskStep t () .expire = some (t.expire, ()) := rfl

end Harness.Unified
