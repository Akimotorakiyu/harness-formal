import Harness.Orchestration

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

end Harness.Linear
