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

/-- 为 issue 注入预算上限（默认 limit = 0 时任何 claim 都不满足预算）。 -/
def Issue.fund (i : Issue) (limit : Nat) : Issue :=
  { i with budget := { i.budget with limit := limit } }

/-- 审批通过：gate 决议为 true（默认 gate 未决议时 claim 不可用）。 -/
def Issue.approve (i : Issue) : Issue :=
  { i with gate := { resolution := some true } }

theorem fund_sets_limit (i : Issue) (limit : Nat) :
    (i.fund limit).budget.limit = limit := rfl

theorem approve_sets_gate (i : Issue) :
    (i.approve).gate.resolution = some true := rfl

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

/-- 审批 + 预算注入后，未分配/未阻塞/无租约的 issue 即可 pool claim。 -/
theorem approve_fund_eligible (i : Issue) (a : AgentId) (limit : Nat)
    (hassignee : i.assignee = none) (hblocked : i.blocked = false)
    (hlease : i.lease = none) (hspent : i.budget.spent < limit) :
    ((i.approve).fund limit).eligible a := by
  simp [Issue.eligible, Issue.approve, Issue.fund, Budget.admits,
    hassignee, hblocked, hlease, hspent]

/-- 默认 issue 先 approve 再 fund 之后即可 claim。 -/
theorem default_approve_fund_eligible (a : AgentId) :
    ((({} : Issue).approve).fund 1).eligible a := by
  refine approve_fund_eligible _ a 1 rfl rfl rfl ?_
  simp

/-- 成功 claim：设置 assignee、状态 claimed、epoch+1、租约；租约从 now 起算 ttl。 -/
def claim (i : Issue) (a : AgentId) (now ttl token : Nat)
    (_h : i.eligible a) : Issue × Lease :=
  let lease : Lease :=
    { epoch := i.epoch + 1, token := token, expires := now + ttl, attempts := i.attempts }
  ({ i with
      assignee := some a
      state := .claimed
      lease := some lease
      epoch := i.epoch + 1 }, lease)

theorem claim_sets_assignee (i : Issue) (a : AgentId) (now ttl token : Nat)
    (h : i.eligible a) : (claim i a now ttl token h).1.assignee = some a := rfl

theorem claim_sets_claimed (i : Issue) (a : AgentId) (now ttl token : Nat)
    (h : i.eligible a) : (claim i a now ttl token h).1.state = .claimed := rfl

theorem claim_expires_exactly (i : Issue) (a : AgentId) (now ttl token : Nat)
    (h : i.eligible a) : (claim i a now ttl token h).2.expires = now + ttl := rfl

/-- claim 在任意 now 立即可用（ttl > 0），并在 now + ttl 到期。 -/
theorem claim_live_at_now (i : Issue) (a : AgentId) (now ttl token : Nat)
    (h : i.eligible a) (httl : 0 < ttl) :
    now < (claim i a now ttl token h).2.expires := by
  simp [claim]
  omega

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

/-- expire 只对持有租约的 issue 生效；无租约时原样返回。 -/
theorem expire_no_lease (i : Issue) (h : i.lease = none) : i.expire = i := by
  simp [Issue.expire, h]

/-- 单一 assignee：claim 后另一个 agent 不能再次 pool claim。 -/
theorem single_assignee_after_claim (i : Issue) (a b : AgentId) (now ttl token : Nat)
    (h : i.eligible a) :
    ¬ (claim i a now ttl token h).1.eligible b := by
  intro hb
  have hsome : (claim i a now ttl token h).1.assignee = some a :=
    claim_sets_assignee i a now ttl token h
  exact assigned_not_pool_eligible (claim i a now ttl token h).1 b a hsome hb

end PaperclipOrchestration
