import Harness.Orchestration

/-! Paperclip 的编排设计：控制平面 + 心跳/租约 + 单一 owner + 预算/审批。

关键不变量：
- push assignment 与 pull pool 互斥：有 assignee 的任务不会被 pool claim 抢走；
- blocked 任务不可 claim；
- 超预算不可 claim；
- 未通过的审批 gate 不可 claim；
- 租约必须匹配 claimEpoch + claimToken，过期写回失败关闭；
- 到期未超过 maxAttempts 回到 ready，否则 poison-pill blocked；
- 成功 claim 后单一 assignee 独占。
-/

namespace PaperclipOrchestration

open Harness.Orchestration

structure Lease where
  epoch : Nat := 0
  token : Nat := 0
  expires : Nat := 300
  attempts : Nat := 0
  deriving Repr

structure Issue where
  assignee : Option AgentId := none
  state : TaskState := .ready
  blocked : Bool := false
  budget : Budget := {}
  gate : Gate := {}
  lease : Option Lease := none
  epoch : Nat := 0
  attempts : Nat := 0
  maxAttempts : Nat := 3
  deriving Repr

/-- pool claim 的资格：未分配、未阻塞、预算允许、审批通过、无活跃租约。 -/
def Issue.eligible (i : Issue) (_a : AgentId) : Prop :=
  i.assignee = none ∧
  i.blocked = false ∧
  i.budget.admits ∧
  i.gate.resolution = some true ∧
  i.lease = none

theorem assigned_not_pool_eligible (i : Issue) (a b : AgentId)
    (h : i.assignee = some b) : ¬ i.eligible a := by
  intro he
  have hnone := he.1
  rw [h] at hnone
  simp at hnone

theorem blocked_not_eligible (i : Issue) (a : AgentId) (h : i.blocked = true) :
    ¬ i.eligible a := by
  intro he
  have hb := he.2.1
  rw [h] at hb
  simp at hb

theorem over_budget_not_eligible (i : Issue) (a : AgentId) (h : ¬ i.budget.admits) :
    ¬ i.eligible a := by
  intro he
  exact h he.2.2.1

theorem gate_unresolved_not_eligible (i : Issue) (a : AgentId)
    (h : i.gate.resolution ≠ some true) : ¬ i.eligible a := by
  intro he
  exact h he.2.2.2.1

theorem lease_held_not_eligible (i : Issue) (a : AgentId) (l : Lease)
    (h : i.lease = some l) : ¬ i.eligible a := by
  intro he
  have hnone := he.2.2.2.2
  rw [h] at hnone
  simp at hnone

/-- 成功 claim：设置 assignee、状态 claimed、epoch+1、租约。 -/
def claim (i : Issue) (a : AgentId) (token : Nat) (_h : i.eligible a) : Issue × Lease :=
  let lease : Lease :=
    { epoch := i.epoch + 1, token := token, expires := 300, attempts := i.attempts }
  ({ i with
      assignee := some a
      state := .claimed
      lease := some lease
      epoch := i.epoch + 1 }, lease)

theorem claim_sets_assignee (i : Issue) (a : AgentId) (token : Nat) (h : i.eligible a) :
    (claim i a token h).1.assignee = some a := rfl

theorem claim_sets_claimed (i : Issue) (a : AgentId) (token : Nat) (h : i.eligible a) :
    (claim i a token h).1.state = .claimed := rfl

/-- 租约写操作必须匹配当前 epoch + token，且未过期；否则 fail closed。 -/
def Issue.mutate (i : Issue) (l : Lease) (now : Nat) : Option Issue :=
  match i.lease with
  | none => none
  | some cur =>
      if cur.epoch = l.epoch ∧ cur.token = l.token ∧ now < cur.expires then
        some { i with state := .completed, lease := none, assignee := none }
      else none

theorem stale_epoch_rejected (i : Issue) (l : Lease) (now : Nat)
    (cur : Lease) (hc : i.lease = some cur) (h : cur.epoch ≠ l.epoch) :
    i.mutate l now = none := by
  simp [Issue.mutate, hc, h]

theorem stale_token_rejected (i : Issue) (l : Lease) (now : Nat)
    (cur : Lease) (hc : i.lease = some cur) (h : cur.token ≠ l.token) :
    i.mutate l now = none := by
  simp [Issue.mutate, hc, h]

theorem expired_rejected (i : Issue) (l : Lease) (now : Nat)
    (cur : Lease) (hc : i.lease = some cur) (h : cur.expires ≤ now) :
    i.mutate l now = none := by
  simp [Issue.mutate, hc, Nat.not_lt.mpr h]

/-- 租约到期：未到 maxAttempts 回到 ready，否则 poison-pill blocked。 -/
def Issue.expire (i : Issue) : Issue :=
  match i.lease with
  | none => i
  | some l =>
      let attempts := l.attempts + 1
      if attempts < i.maxAttempts then
        { i with lease := none, assignee := none, state := .ready,
                 attempts := attempts, epoch := i.epoch + 1 }
      else
        { i with lease := none, assignee := none, state := .blocked,
                 attempts := attempts, epoch := i.epoch + 1 }

theorem expire_requeues (i : Issue) (l : Lease) (h : i.lease = some l)
    (hattempts : l.attempts + 1 < i.maxAttempts) :
    (i.expire).state = .ready := by
  simp [Issue.expire, h, hattempts]

theorem expire_poison (i : Issue) (l : Lease) (h : i.lease = some l)
    (hattempts : i.maxAttempts ≤ l.attempts + 1) :
    (i.expire).state = .blocked := by
  simp [Issue.expire, h, Nat.not_lt.mpr hattempts]

theorem expire_increments_epoch (i : Issue) (l : Lease) (h : i.lease = some l) :
    (i.expire).epoch = i.epoch + 1 := by
  by_cases hc : l.attempts + 1 < i.maxAttempts
  · simp [Issue.expire, h, hc]
  · simp [Issue.expire, h, hc]

/-- 单一 assignee：claim 后另一个 agent 不能再次 pool claim。 -/
theorem single_assignee_after_claim (i : Issue) (a b : AgentId) (token : Nat)
    (h : i.eligible a) :
    ¬ (claim i a token h).1.eligible b := by
  intro hb
  have hsome : (claim i a token h).1.assignee = some a := claim_sets_assignee i a token h
  exact assigned_not_pool_eligible (claim i a token h).1 b a hsome hb

end PaperclipOrchestration
