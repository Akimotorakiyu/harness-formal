/-!
# Agent 编排的通用框架

编排层把「谁在什么时候可以做什么」拆成几个可组合的判定：

1. **Task 生命周期**：claim / complete / expire，带 epoch + token 的 fencing。
2. **Gate**：第一个决议生效，冲突的后续决议被拒绝。
3. **Queue 资格**：ready、blocked、assigned-elsewhere 的互斥。
4. **Grant**：子 agent 的权限不得超过父 agent。
5. **Budget**：超预算不进入执行。
6. **Handoff**：历史转移受 cap 限制，新 prompt 不被截断。
7. **Event source**：ack 表示意图已提交，effect 在提交之后。

具体编排系统在 `ThirdPartyAnalysis/Orchestration/` 中接入这些结构。
-/

namespace Harness.Orchestration

abbrev TaskId := Nat
abbrev AgentId := Nat

/-! ## 1. Task 生命周期 -/

inductive TaskState where
  | pending
  | ready
  | claimed
  | completed
  | failed
  | blocked
  deriving Repr, DecidableEq

/-- 终态：不会再被 claim/complete/expire 推进。 -/
def TaskState.isTerminal : TaskState → Bool
  | .completed => true
  | .failed => true
  | .blocked => true
  | _ => false

structure Task where
  state : TaskState := .pending
  epoch : Nat := 0
  attempts : Nat := 0
  maxAttempts : Nat := 3
  token : Nat := 0
  assignee : Option AgentId := none
  depsDone : Bool := false
  gateOpen : Bool := false
  budgetOk : Bool := true
  assignedElsewhere : Bool := false
  deriving Repr

/-- claim 的完整前置条件。 -/
def Task.canClaim (t : Task) (a : AgentId) : Prop :=
  t.state = .ready ∧
  t.depsDone = true ∧
  t.gateOpen = true ∧
  t.budgetOk = true ∧
  t.assignedElsewhere = false ∧
  (t.assignee = none ∨ t.assignee = some a)

/-- 成功 claim：epoch 与 token 各加一，状态变为 claimed。 -/
def Task.claim (t : Task) (a : AgentId) (_h : t.canClaim a) : Task :=
  { t with
      state := .claimed
      epoch := t.epoch + 1
      token := t.token + 1
      assignee := some a }

theorem claim_requires_ready {t : Task} {a : AgentId} (h : t.canClaim a) :
    t.state = .ready := h.1

theorem claim_requires_deps {t : Task} {a : AgentId} (h : t.canClaim a) :
    t.depsDone = true := h.2.1

theorem claim_requires_gate {t : Task} {a : AgentId} (h : t.canClaim a) :
    t.gateOpen = true := h.2.2.1

theorem claim_requires_budget {t : Task} {a : AgentId} (h : t.canClaim a) :
    t.budgetOk = true := h.2.2.2.1

theorem claim_not_assigned_elsewhere {t : Task} {a : AgentId} (h : t.canClaim a) :
    t.assignedElsewhere = false := h.2.2.2.2.1

theorem claim_sets_assignee (t : Task) (a : AgentId) (h : t.canClaim a) :
    (t.claim a h).assignee = some a := rfl

theorem claim_epoch_inc (t : Task) (a : AgentId) (h : t.canClaim a) :
    (t.claim a h).epoch = t.epoch + 1 := rfl

/-- 完成必须匹配当前 epoch、token 与 assignee；`ok` 决定 completed/failed。 -/
def Task.complete (t : Task) (a : AgentId) (epoch token : Nat) (ok : Bool) : Option Task :=
  if t.state = .claimed ∧ t.epoch = epoch ∧ t.token = token ∧ t.assignee = some a then
    some { t with state := if ok then .completed else .failed }
  else none

theorem complete_stale_epoch (t : Task) (a : AgentId) (epoch token : Nat) (ok : Bool)
    (h : t.epoch ≠ epoch) : t.complete a epoch token ok = none := by
  simp [Task.complete, h]

theorem complete_stale_token (t : Task) (a : AgentId) (epoch token : Nat) (ok : Bool)
    (h : t.token ≠ token) : t.complete a epoch token ok = none := by
  simp [Task.complete, h]

theorem complete_wrong_agent (t : Task) (a : AgentId) (epoch token : Nat) (ok : Bool)
    (h : t.assignee ≠ some a) : t.complete a epoch token ok = none := by
  simp [Task.complete, h]

theorem complete_once (t : Task) (a : AgentId) (epoch token : Nat) (ok : Bool)
    (h : t.state = .completed) : t.complete a epoch token ok = none := by
  simp [Task.complete, h]

theorem complete_sets_state (t : Task) (a : AgentId) (epoch token : Nat) (ok : Bool)
    (t' : Task) (h : t.complete a epoch token ok = some t') :
    t'.state = (if ok then .completed else .failed) := by
  unfold Task.complete at h
  split at h
  · simp at h
    subst h
    rfl
  · simp at h

/-- 租约到期：只对已 claim 的任务生效；epoch/token 递增，
    未到 maxAttempts 则回到 ready，否则 blocked。 -/
def Task.expire (t : Task) : Task :=
  if t.state = .claimed then
    let attempts := t.attempts + 1
    { t with
        attempts := attempts
        epoch := t.epoch + 1
        token := t.token + 1
        state := if attempts < t.maxAttempts then .ready else .blocked
        assignee := none }
  else t

theorem expire_epoch_inc (t : Task) (hstate : t.state = .claimed) :
    (t.expire).epoch = t.epoch + 1 := by
  simp [Task.expire, hstate]

theorem expire_poison (t : Task) (hstate : t.state = .claimed)
    (h : t.maxAttempts ≤ t.attempts + 1) :
    (t.expire).state = .blocked := by
  simp [Task.expire, hstate, h]

theorem expire_requeue (t : Task) (hstate : t.state = .claimed)
    (h : t.attempts + 1 < t.maxAttempts) :
    (t.expire).state = .ready := by
  simp [Task.expire, hstate, h]

/-- 非 claimed 任务不会因 expire 改变状态。 -/
theorem expire_not_claimed (t : Task) (hstate : t.state ≠ .claimed) :
    t.expire = t := by
  simp [Task.expire, hstate]

theorem blocked_cannot_claim (t : Task) (a : AgentId) (h : t.state = .blocked) :
    ¬ t.canClaim a := by
  intro hc
  exact (by simpa [h] using hc.1 : False)

/-! ## 2. Gate：第一个决议生效 -/

structure Gate where
  resolution : Option Bool := none
  deriving Repr

def Gate.resolve (g : Gate) (v : Bool) : Option Gate :=
  match g.resolution with
  | none => some { resolution := some v }
  | some old => if old = v then some g else none

theorem gate_first_wins (g : Gate) (v : Bool) (h : g.resolution = none) :
    (g.resolve v).map (fun g' => g'.resolution) = some (some v) := by
  simp [Gate.resolve, h]

theorem gate_same_idempotent (g : Gate) (v : Bool) (h : g.resolution = some v) :
    g.resolve v = some g := by
  simp [Gate.resolve, h]

theorem gate_conflict_rejected (g : Gate) (old new : Bool)
    (h : g.resolution = some old) (hne : old ≠ new) :
    g.resolve new = none := by
  simp [Gate.resolve, h, hne]

/-! ## 3. DAG：依赖完成的就绪条件 -/

structure Dag where
  tasks : List TaskId := []
  deps : TaskId → List TaskId := fun _ => []
  done : TaskId → Bool := fun _ => false

def Dag.ready (d : Dag) (t : TaskId) : Prop :=
  t ∈ d.tasks ∧ (d.deps t).all d.done = true

theorem ready_requires_dep_done (d : Dag) (t x : TaskId)
    (h : d.ready t) (hx : x ∈ d.deps t) : d.done x = true :=
  List.all_eq_true.mp h.2 x hx

theorem ready_task_member (d : Dag) (t : TaskId) (h : d.ready t) : t ∈ d.tasks := h.1

/-! ## 4. Queue 资格 -/

structure Queue where
  ready : List TaskId := []
  blocked : List TaskId := []
  assignee : TaskId → Option AgentId := fun _ => none

def Queue.eligible (q : Queue) (t : TaskId) (a : AgentId) : Prop :=
  t ∈ q.ready ∧ t ∉ q.blocked ∧
    (q.assignee t = none ∨ q.assignee t = some a)

theorem assigned_elsewhere_not_eligible (q : Queue) (t : TaskId) (a b : AgentId)
    (h : q.assignee t = some b) (hne : b ≠ a) : ¬ q.eligible t a := by
  intro he
  rcases he.2.2 with hnone | hsome
  · rw [h] at hnone
    simp at hnone
  · rw [h] at hsome
    simp at hsome
    exact hne hsome

theorem blocked_not_eligible (q : Queue) (t : TaskId) (a : AgentId)
    (h : t ∈ q.blocked) : ¬ q.eligible t a := by
  intro he
  exact he.2.1 h

/-- ready 中的元素才能被取。 -/
theorem eligible_ready (q : Queue) (t : TaskId) (a : AgentId)
    (h : q.eligible t a) : t ∈ q.ready := h.1

/-! ## 4. Grant：子权限不得超过父权限 -/

structure Grant where
  read : Bool := false
  write : Bool := false
  exec : Bool := false
  deriving Repr, DecidableEq

def Grant.le (child parent : Grant) : Prop :=
  (child.read = true → parent.read = true) ∧
  (child.write = true → parent.write = true) ∧
  (child.exec = true → parent.exec = true)

theorem grant_le_refl (g : Grant) : g.le g := by
  unfold Grant.le
  exact ⟨fun h => h, fun h => h, fun h => h⟩

theorem grant_le_trans {a b c : Grant} (hab : a.le b) (hbc : b.le c) : a.le c := by
  unfold Grant.le at *
  exact ⟨fun h => hbc.1 (hab.1 h),
         fun h => hbc.2.1 (hab.2.1 h),
         fun h => hbc.2.2 (hab.2.2 h)⟩

/-- 子 agent 的每个权限都能在父 agent 中找到。 -/
theorem child_permission_subset {child parent : Grant} (h : child.le parent) :
    (child.read = true → parent.read = true) ∧
    (child.write = true → parent.write = true) ∧
    (child.exec = true → parent.exec = true) := h

/-! ## 5. Budget -/

structure Budget where
  spent : Nat := 0
  limit : Nat := 0
  deriving Repr

def Budget.admits (b : Budget) : Prop := b.spent < b.limit

theorem over_budget_not_admitted (b : Budget) (h : b.limit ≤ b.spent) :
    ¬ b.admits := by
  intro ha
  unfold Budget.admits at ha
  omega

theorem under_budget_admitted (b : Budget) (h : b.spent < b.limit) : b.admits := h

/-! ## 6. Handoff：预算内转移，prompt 不变 -/

/-- 返回 (转移的历史 token, 原始 prompt token, cap)。 -/
def handoff (cap history promptTokens : Nat) : Nat × Nat × Nat :=
  (min cap history, promptTokens, cap)

theorem handoff_history_le_cap (cap history promptTokens : Nat) :
    (handoff cap history promptTokens).1 ≤ cap := by
  simp [handoff]
  exact Nat.min_le_left _ _

theorem handoff_prompt_unchanged (cap history promptTokens : Nat) :
    (handoff cap history promptTokens).2.1 = promptTokens := rfl

/-! ## 7. Event source：ack = 意图已提交，effect 在提交之后 -/

inductive Command where
  | start
  | complete
  | approve
  deriving Repr, DecidableEq

inductive Event where
  | committed (c : Command)
  | effect (c : Command)
  deriving Repr, DecidableEq

structure Journal where
  events : List Event := []
  deriving Repr

def Journal.commit (j : Journal) (c : Command) : Journal :=
  { events := j.events ++ [Event.committed c] }

def Journal.acked (j : Journal) (c : Command) : Prop :=
  Event.committed c ∈ j.events

def Journal.applyEffect (j : Journal) (c : Command) : Option Journal :=
  if Event.committed c ∈ j.events then
    some { events := j.events ++ [Event.effect c] }
  else none

theorem commit_acked (j : Journal) (c : Command) : (j.commit c).acked c := by
  unfold Journal.acked Journal.commit
  simp

theorem apply_effect_requires_commit (j : Journal) (c : Command) (j' : Journal)
    (h : j.applyEffect c = some j') : j.acked c := by
  unfold Journal.applyEffect at h
  split at h
  · assumption
  · simp at h

theorem ack_implies_committed (j : Journal) (c : Command) (h : j.acked c) :
    Event.committed c ∈ j.events := h

end Harness.Orchestration
