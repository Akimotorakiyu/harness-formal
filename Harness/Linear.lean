import Harness.Unified

/-!
# 线性凭证

`LinearCap Cap` 是一个最多持有一个 `Cap` 的资源：

- `issue`：空 → 持有；已持有则失败。
- `consume`：持有且匹配 → 空；不匹配/空则失败。

由此证明「不能复制、不能二次消费」，并接到 `Task` 的 `epoch + token` 凭证上。
-/

namespace Harness.Linear

open Harness.Orchestration (AgentId TaskState)

structure LinearCap (Cap : Type) where
  holder : Option Cap
  deriving Repr

def LinearCap.empty : LinearCap Cap := { holder := none }

def LinearCap.issue [DecidableEq Cap] (c : LinearCap Cap) (cap : Cap) : Option (LinearCap Cap) :=
  if c.holder = none then some { holder := some cap } else none

def LinearCap.consume [DecidableEq Cap] (c : LinearCap Cap) (cap : Cap) : Option (LinearCap Cap) :=
  if c.holder = some cap then some { holder := none } else none

theorem issue_empty [DecidableEq Cap] (cap : Cap) :
    (LinearCap.empty : LinearCap Cap).issue cap = some { holder := some cap } := by
  simp [LinearCap.issue, LinearCap.empty]

theorem issue_held_fails [DecidableEq Cap] (c : LinearCap Cap) (cap : Cap)
    (h : c.holder ≠ none) : c.issue cap = none := by
  simp [LinearCap.issue, h]

theorem consume_empty_fails [DecidableEq Cap] (cap : Cap) :
    (LinearCap.empty : LinearCap Cap).consume cap = none := by
  simp [LinearCap.consume, LinearCap.empty]

theorem consume_some [DecidableEq Cap] (c : LinearCap Cap) (cap : Cap)
    (h : c.holder = some cap) : c.consume cap = some { holder := none } := by
  simp [LinearCap.consume, h]

theorem consume_wrong_fails [DecidableEq Cap] (c : LinearCap Cap) (held cap : Cap)
    (h : c.holder = some held) (hne : held ≠ cap) : c.consume cap = none := by
  simp [LinearCap.consume, h, hne]

/-- 同一凭证不能被 issue 两次。 -/
theorem issue_twice_none [DecidableEq Cap] (c : LinearCap Cap) (a b : Cap) :
    (c.issue a).bind (fun c' => c'.issue b) = none := by
  by_cases h : c.holder = none
  · simp [LinearCap.issue, h]
  · simp [LinearCap.issue, h]

/-- 同一凭证不能被 consume 两次。 -/
theorem consume_twice_none [DecidableEq Cap] (c : LinearCap Cap) (a : Cap) :
    (c.consume a).bind (fun c' => c'.consume a) = none := by
  by_cases h : c.holder = some a
  · simp [LinearCap.consume, h]
  · simp [LinearCap.consume, h]

/-- issue 后 consume 回到空。 -/
theorem issue_consume_roundtrip [DecidableEq Cap] (cap : Cap) :
    ((LinearCap.empty : LinearCap Cap).issue cap).bind (fun c => c.consume cap) =
      some { holder := none } := by
  simp [LinearCap.issue, LinearCap.consume, LinearCap.empty]

/-! ## Task 的 epoch + token 作为线性凭证 -/

abbrev OTask := Harness.Orchestration.Task

/-- 只有 claimed 状态持有 `(epoch, token)` 凭证。 -/
def taskCap (t : OTask) : Option (Nat × Nat) :=
  if t.state = .claimed then some (t.epoch, t.token) else none

theorem taskCap_claim (t : OTask) (a : AgentId) (h : t.canClaim a) :
    taskCap (t.claim a h) = some ((t.claim a h).epoch, (t.claim a h).token) := by
  simp [taskCap, Harness.Orchestration.Task.claim]

theorem taskCap_complete_none (t : OTask) (a : AgentId) (epoch token : Nat) (ok : Bool)
    (t' : OTask) (h : t.complete a epoch token ok = some t') : taskCap t' = none := by
  have hs := Harness.Orchestration.complete_sets_state t a epoch token ok t' h
  unfold taskCap
  rw [hs]
  by_cases hok : ok <;> simp [hok]

/-- claimed 状态不能再被另一个 agent claim。 -/
theorem claimed_not_canClaim (t : OTask) (a : AgentId) (h : t.state = .claimed) :
    ¬ t.canClaim a := by
  simp [Harness.Orchestration.Task.canClaim, h]

/-- claim 之后，另一个 agent 不能再次 claim 同一任务。 -/
theorem claim_blocks_other (t : OTask) (a b : AgentId) (h : t.canClaim a) :
    ¬ (t.claim a h).canClaim b := by
  have hstate : (t.claim a h).state = .claimed := rfl
  exact claimed_not_canClaim (t.claim a h) b hstate

/-! ## 把线性凭证接进 `System` -/

open Harness.Unified

/-- 凭证计数：线性资源只能是 0 或 1。 -/
def LinearCap.count (c : LinearCap Cap) : Nat :=
  match c.holder with
  | none => 0
  | some _ => 1

theorem LinearCap.count_le_one (c : LinearCap Cap) : c.count ≤ 1 := by
  unfold LinearCap.count
  cases c.holder <;> simp

/-- 一个 `System` 的每一步只允许「获取、释放或保持」当前凭证，不能复制。 -/
def LinearCaps (m : System S C Cmd (LinearCap Cap)) : Prop :=
  ∀ s κ c s' κ', m.step s κ c = some (s', κ') →
    (κ.holder = none ∧ ∃ k, κ'.holder = some k) ∨
    (∃ k, κ.holder = some k ∧ κ'.holder = none) ∨
    (∃ k, κ.holder = some k ∧ κ'.holder = some k)

/-- 当前状态最多只有一个当前凭证（`Option` 的结构保证）。 -/
theorem current_cap_single (m : System S C Cmd (LinearCap Cap)) (s : S)
    (k₁ k₂ : LinearCap Cap) (h₁ : m.current s = some k₁) (h₂ : m.current s = some k₂) :
    k₁ = k₂ := by
  rw [h₁] at h₂
  exact Option.some.inj h₂

/-- 持有凭证 `k` 时，下一步只能释放它或继续持有同一个 `k`，不能换成第二个凭证。 -/
theorem linear_caps_no_duplicate (m : System S C Cmd (LinearCap Cap))
    (hlin : LinearCaps m) (s : S) (κ : LinearCap Cap) (c : Cmd) (s' : S)
    (κ' : LinearCap Cap) (hstep : m.step s κ c = some (s', κ')) (k : Cap)
    (hheld : κ.holder = some k) :
    κ'.holder = none ∨ κ'.holder = some k := by
  rcases hlin s κ c s' κ' hstep with hacquire | hrelease | hkeep
  · rw [hheld] at hacquire
    simp at hacquire
  · obtain ⟨k', hk', hnone⟩ := hrelease
    rw [hheld] at hk'
    injection hk' with h
    subst h
    exact Or.inl hnone
  · obtain ⟨k', hk', hsome⟩ := hkeep
    rw [hheld] at hk'
    injection hk' with h
    subst h
    exact Or.inr hsome

/-- 凭证计数永远 ≤ 1。 -/
theorem linear_cap_count_le_one (c : LinearCap Cap) : c.count ≤ 1 :=
  LinearCap.count_le_one c

/-- `Task` 的 `(epoch, token)` 直接包装成线性凭证。 -/
def taskLinearCap (t : OTask) : LinearCap (Nat × Nat) :=
  { holder := taskCap t }

theorem taskLinearCap_claim (t : OTask) (a : AgentId) (h : t.canClaim a) :
    taskLinearCap (t.claim a h) =
      { holder := some ((t.claim a h).epoch, (t.claim a h).token) } := by
  simp [taskLinearCap, taskCap_claim]

theorem taskLinearCap_complete_none (t : OTask) (a : AgentId) (epoch token : Nat)
    (ok : Bool) (t' : OTask) (h : t.complete a epoch token ok = some t') :
    taskLinearCap t' = { holder := none } := by
  simp [taskLinearCap, taskCap_complete_none t a epoch token ok t' h]

end Harness.Linear
