import Harness.Dag
import Harness.Plugin

/-!
# 任务/业务状态机：分叉合并、并发组、失败重试、裁决撤销

前面的文件证明的是 harness / plugin 框架的性质。本文件把镜头转到**一个业务任务**
本身：

- 分叉 → 分支 → 合并（fork / join）；
- 任务之间是 DAG，join 要求所有分支成功且 DAG 就绪；
- “必须同时执行”的并发组，要么全部启动，要么都不启动；
- 失败 → 重试 / 耗尽；
- 调研 → 方案 → 裁决 → 撤销 / 拒绝；
- 状态与转移的完备性：所有状态都在枚举里，所有合法转移都可达。

不形式化：真实调度器、网络、数据库、人的审批 UI。
-/

namespace Harness.Workflow

open Harness.Orchestration (TaskId Dag)

/-! ## 1. 单任务状态机 -/

inductive WorkStatus where
  | pending
  | ready
  | running
  | retrying
  | waiting
  | succeeded
  | failed
  | blocked
  | cancelled
  | rejected
  deriving Repr, DecidableEq

/-- 所有业务状态；用来证明状态枚举完备。 -/
def WorkStatus.all : List WorkStatus :=
  [.pending, .ready, .running, .retrying, .waiting,
   .succeeded, .failed, .blocked, .cancelled, .rejected]

theorem WorkStatus.mem_all (s : WorkStatus) : s ∈ WorkStatus.all := by
  cases s <;> simp [WorkStatus.all]

inductive WorkAction where
  | activate
  | start
  | succeed
  | fail
  | retry
  | block
  | unblock
  | wait
  | cancel
  | reject
  deriving Repr, DecidableEq

def WorkAction.all : List WorkAction :=
  [.activate, .start, .succeed, .fail, .retry, .block, .unblock, .wait, .cancel, .reject]

theorem WorkAction.mem_all (a : WorkAction) : a ∈ WorkAction.all := by
  cases a <;> simp [WorkAction.all]

structure WorkTask where
  status : WorkStatus := .pending
  attempts : Nat := 0
  maxAttempts : Nat := 3
  epoch : Nat := 0
  deriving Repr, DecidableEq

/-- 单任务转移。非法转移返回 `none`，不静默跨状态。 -/
def WorkTask.step (t : WorkTask) (a : WorkAction) : Option WorkTask :=
  match a, t.status with
  | .activate, .pending => some { t with status := .ready }
  | .start, .ready => some { t with status := .running, epoch := t.epoch + 1 }
  | .succeed, .running => some { t with status := .succeeded }
  | .fail, .running =>
      if t.attempts + 1 < t.maxAttempts then
        some { t with status := .retrying, attempts := t.attempts + 1 }
      else
        some { t with status := .failed, attempts := t.attempts + 1 }
  | .retry, .retrying => some { t with status := .running, epoch := t.epoch + 1 }
  | .block, .ready => some { t with status := .blocked }
  | .unblock, .blocked => some { t with status := .ready }
  | .wait, .ready => some { t with status := .waiting }
  | .wait, .running => some { t with status := .waiting }
  | .cancel, .pending => some { t with status := .cancelled }
  | .cancel, .ready => some { t with status := .cancelled }
  | .cancel, .running => some { t with status := .cancelled }
  | .cancel, .retrying => some { t with status := .cancelled }
  | .cancel, .blocked => some { t with status := .cancelled }
  | .reject, .waiting => some { t with status := .rejected }
  | .reject, .ready => some { t with status := .rejected }
  | .reject, .blocked => some { t with status := .rejected }
  | _, _ => none

theorem WorkTask.step_status_mem (t : WorkTask) (a : WorkAction)
    (t' : WorkTask) (_h : t.step a = some t') : t'.status ∈ WorkStatus.all :=
  WorkStatus.mem_all t'.status

/-- 启动后进入 running；不会出现“启动但还在 ready”。 -/
theorem start_enters_running (t t' : WorkTask)
    (h : t.step .start = some t') : t'.status = .running := by
  cases hs : t.status <;> simp [WorkTask.step, hs] at h
  subst t'
  rfl

/-- 失败在达到上限时进入 failed，否则进入 retrying。 -/
theorem fail_enters_retry_or_failed (t t' : WorkTask)
    (h : t.step .fail = some t') :
    t'.status = .retrying ∨ t'.status = .failed := by
  cases hs : t.status <;> simp [WorkTask.step, hs] at h
  split at h
  · simp at h
    subst t'
    simp
  · simp at h
    subst t'
    simp

/-- retry 只能从 retrying 发起，并推进 epoch。 -/

theorem fail_requires_running (t t' : WorkTask)
    (h : t.step .fail = some t') : t.status = .running := by
  cases hs : t.status <;> simp [WorkTask.step, hs] at h ⊢

theorem retry_enters_running (t t' : WorkTask)
    (h : t.step .retry = some t') : t'.status = .running := by
  cases hs : t.status <;> simp [WorkTask.step, hs] at h
  subst t'
  rfl


theorem fail_failed_iff (t t' : WorkTask)
    (h : t.step .fail = some t') :
    t'.status = .failed ↔ t.maxAttempts ≤ t.attempts + 1 := by
  cases hs : t.status <;> simp [WorkTask.step, hs] at h
  split at h
  · simp at h
    subst t'
    constructor
    · intro hf
      cases hf
    · intro hle
      omega
  · simp at h
    subst t'
    constructor
    · intro _
      omega
    · intro _
      rfl


theorem retry_requires_retrying (t t' : WorkTask)
    (h : t.step .retry = some t') : t.status = .retrying := by
  cases hs : t.status <;> simp [WorkTask.step, hs] at h ⊢


theorem fail_increments_attempts (t t' : WorkTask)
    (h : t.step .fail = some t') : t'.attempts = t.attempts + 1 := by
  cases hs : t.status <;> simp [WorkTask.step, hs] at h
  · split at h <;> simp at h
    · subst t'; rfl
    · subst t'; rfl

theorem retry_preserves_attempts (t t' : WorkTask)
    (h : t.step .retry = some t') : t'.attempts = t.attempts := by
  cases hs : t.status <;> simp [WorkTask.step, hs] at h
  subst t'
  rfl

theorem fail_then_retry_attempts (t t1 t2 : WorkTask)
    (hf : t.step .fail = some t1) (hr : t1.step .retry = some t2) :
    t2.attempts = t.attempts + 1 := by
  rw [retry_preserves_attempts t1 t2 hr,
      fail_increments_attempts t t1 hf]

theorem fail_then_retry_running (t t1 t2 : WorkTask)
    (_hf : t.step .fail = some t1) (hr : t1.step .retry = some t2) :
    t2.status = .running :=
  retry_enters_running t1 t2 hr


/-- 一次失败 +（若进入 retrying）重试。 -/
def WorkTask.failRetry (t : WorkTask) : Option WorkTask :=
  match t.step .fail with
  | none => none
  | some t1 =>
      match t1.step .retry with
      | none => some t1
      | some t2 => some t2

theorem failRetry_status (t t' : WorkTask)
    (h : t.failRetry = some t') :
    t'.status = .running ∨ t'.status = .retrying ∨ t'.status = .failed := by
  unfold WorkTask.failRetry at h
  cases hf : t.step .fail with
  | none => simp [hf] at h
  | some t1 =>
      cases hr : t1.step .retry with
      | none =>
          simp [hf, hr] at h
          subst h
          right
          exact fail_enters_retry_or_failed t t1 hf
      | some t2 =>
          simp [hf, hr] at h
          subst h
          left
          exact retry_enters_running t1 t2 hr

theorem failRetry_attempts (t t' : WorkTask)
    (h : t.failRetry = some t') :
    t'.attempts = t.attempts + 1 := by
  unfold WorkTask.failRetry at h
  cases hf : t.step .fail with
  | none => simp [hf] at h
  | some t1 =>
      cases hr : t1.step .retry with
      | none =>
          simp [hf, hr] at h
          subst h
          exact fail_increments_attempts t t1 hf
      | some t2 =>
          simp [hf, hr] at h
          subst h
          exact fail_then_retry_attempts t t1 t2 hf hr


theorem failRetry_failed_none (t : WorkTask) (h : t.status = .failed) :
    t.failRetry = none := by
  unfold WorkTask.failRetry
  simp [WorkTask.step, h]

theorem failRetry_succeeded_none (t : WorkTask) (h : t.status = .succeeded) :
    t.failRetry = none := by
  unfold WorkTask.failRetry
  simp [WorkTask.step, h]

theorem retry_increments_epoch (t t' : WorkTask)
    (h : t.step .retry = some t') : t'.epoch = t.epoch + 1 := by
  cases hs : t.status <;> simp [WorkTask.step, hs] at h
  subst t'
  rfl

/-- 成功是吸收态之一：succeeded 不能再 start/succeed/retry。 -/
theorem succeeded_cannot_restart (t _t' : WorkTask)
    (h : t.status = .succeeded) (a : WorkAction)
    (ha : a = .start ∨ a = .succeed ∨ a = .retry) : t.step a = none := by
  rcases ha with rfl | rfl | rfl <;> simp [WorkTask.step, h]

/-- 取消是吸收态：cancelled 不能再进入 running。 -/
theorem cancelled_cannot_start (t _t' : WorkTask)
    (h : t.status = .cancelled) : t.step .start = none := by
  simp [WorkTask.step, h]

/-- 拒绝后不能再 start。 -/
theorem rejected_cannot_start (t _t' : WorkTask)
    (h : t.status = .rejected) : t.step .start = none := by
  simp [WorkTask.step, h]

/-! ## 2. 并发组：全部启动或全不启动 -/

structure WorkGroup where
  tasks : List WorkTask
  deriving Repr

def WorkGroup.allReady (g : WorkGroup) : Bool :=
  g.tasks.all (fun t => decide (t.status = .ready))

theorem allReady_true_iff (g : WorkGroup) :
    g.allReady = true ↔ ∀ t ∈ g.tasks, t.status = .ready := by
  unfold WorkGroup.allReady
  rw [List.all_eq_true]
  constructor
  · intro h t ht
    simpa using h t ht
  · intro h t ht
    simp [h t ht]

/-- 原子启动：所有任务 ready 时一起进入 running；否则返回 none。 -/
def WorkGroup.startAll (g : WorkGroup) : Option WorkGroup :=
  if g.allReady then
    some { tasks := g.tasks.map (fun t => { t with status := .running }) }
  else none

theorem startAll_some_all_running (g g' : WorkGroup)
    (h : g.startAll = some g') :
    (∀ t ∈ g.tasks, t.status = .ready) ∧
    (∀ t ∈ g'.tasks, t.status = .running) := by
  unfold WorkGroup.startAll at h
  split at h
  · rename_i hready
    constructor
    · exact (allReady_true_iff g).mp hready
    · simp at h
      subst h
      intro t ht
      rw [List.mem_map] at ht
      obtain ⟨orig, _, rfl⟩ := ht
      simp
  · simp at h

theorem startAll_none_iff_not_all_ready (g : WorkGroup) :
    g.startAll = none ↔ g.allReady = false := by
  unfold WorkGroup.startAll
  split <;> simp_all

/-! ## 3. 分叉 / 合并：join 要求所有分支成功且 DAG 就绪 -/

structure ForkJoin where
  fork : TaskId
  branches : List TaskId
  join : TaskId

structure TaskGraph where
  dag : Dag
  task : TaskId → WorkTask

/-- join 就绪：DAG 认为 ready，且所有分支都 succeeded。 -/
def TaskGraph.joinReady (g : TaskGraph) (f : ForkJoin) : Prop :=
  g.dag.ready f.join ∧ ∀ b ∈ f.branches, (g.task b).status = .succeeded

theorem join_requires_dag_ready (g : TaskGraph) (f : ForkJoin)
    (h : g.joinReady f) : g.dag.ready f.join := h.1

theorem join_requires_all_branches (g : TaskGraph) (f : ForkJoin)
    (h : g.joinReady f) : ∀ b ∈ f.branches, (g.task b).status = .succeeded := h.2

theorem failed_branch_blocks_join (g : TaskGraph) (f : ForkJoin) (b : TaskId)
    (hb : b ∈ f.branches) (hfail : (g.task b).status = .failed) :
    ¬ g.joinReady f := by
  intro h
  have hs := h.2 b hb
  rw [hfail] at hs
  cases hs

theorem cancelled_branch_blocks_join (g : TaskGraph) (f : ForkJoin) (b : TaskId)
    (hb : b ∈ f.branches) (hcancel : (g.task b).status = .cancelled) :
    ¬ g.joinReady f := by
  intro h
  have hs := h.2 b hb
  rw [hcancel] at hs
  cases hs



/-- 合并动作：在所有分支成功后把 join 任务置为 succeeded。 -/
def TaskGraph.joinDone (g : TaskGraph) (f : ForkJoin) : TaskGraph :=
  { g with
    task := fun id =>
      if id = f.join then { g.task id with status := .succeeded }
      else g.task id }

theorem joinDone_join_status (g : TaskGraph) (f : ForkJoin) :
    ((g.joinDone f).task f.join).status = .succeeded := by
  simp [TaskGraph.joinDone]

theorem joinDone_other_status (g : TaskGraph) (f : ForkJoin) (id : TaskId)
    (hid : id ≠ f.join) :
    (g.joinDone f).task id = g.task id := by
  simp [TaskGraph.joinDone, hid]


/-- 只有在 `joinReady` 时才允许执行合并。 -/
noncomputable def TaskGraph.join (g : TaskGraph) (f : ForkJoin) : Option TaskGraph := by
  classical
  exact if g.joinReady f then some (g.joinDone f) else none

theorem join_some_ready (g g' : TaskGraph) (f : ForkJoin)
    (h : g.join f = some g') : g.joinReady f := by
  unfold TaskGraph.join at h
  split at h
  · assumption
  · simp at h





theorem join_some_dag (g g' : TaskGraph) (f : ForkJoin)
    (h : g.join f = some g') : g'.dag = g.dag := by
  classical
  unfold TaskGraph.join at h
  split at h
  · simp at h
    subst h
    rfl
  · simp at h

theorem join_some_other_status (g g' : TaskGraph) (f : ForkJoin) (id : TaskId)
    (h : g.join f = some g') (hid : id ≠ f.join) :
    g'.task id = g.task id := by
  classical
  unfold TaskGraph.join at h
  split at h
  · simp at h
    subst h
    exact joinDone_other_status g f id hid
  · simp at h

theorem join_some_join_status (g g' : TaskGraph) (f : ForkJoin)
    (h : g.join f = some g') :
    (g'.task f.join).status = .succeeded := by
  classical
  unfold TaskGraph.join at h
  split at h
  · simp at h
    subst h
    exact joinDone_join_status g f
  · simp at h

theorem join_some_of_ready (g : TaskGraph) (f : ForkJoin)
    (h : g.joinReady f) : ∃ g', g.join f = some g' := by
  classical
  unfold TaskGraph.join
  simp [h]

theorem join_none_not_ready (g : TaskGraph) (f : ForkJoin)
    (h : g.join f = none) : ¬ g.joinReady f := by
  unfold TaskGraph.join at h
  split at h
  · simp at h
  · assumption


/-! ## 4. 裁决 / 撤销 / 拒绝 -/

inductive DecisionStage where
  | proposed
  | investigating
  | planned
  | arbitrating
  | accepted
  | rejected
  | revoked
  deriving Repr, DecidableEq

def DecisionStage.all : List DecisionStage :=
  [.proposed, .investigating, .planned, .arbitrating, .accepted, .rejected, .revoked]

theorem DecisionStage.mem_all (s : DecisionStage) : s ∈ DecisionStage.all := by
  cases s <;> simp [DecisionStage.all]

inductive DecisionAction where
  | investigate
  | plan
  | arbitrate
  | accept
  | reject
  | revoke
  deriving Repr, DecidableEq

def DecisionAction.all : List DecisionAction :=
  [.investigate, .plan, .arbitrate, .accept, .reject, .revoke]

theorem DecisionAction.mem_all (a : DecisionAction) : a ∈ DecisionAction.all := by
  cases a <;> simp [DecisionAction.all]

structure Decision where
  stage : DecisionStage := .proposed
  revision : Nat := 0
  deriving Repr, DecidableEq

/-- 决策状态机：调研 → 方案 → 裁决 → 接受/拒绝/撤销。 -/
def Decision.step (d : Decision) (a : DecisionAction) : Option Decision :=
  match a, d.stage with
  | .investigate, .proposed => some { d with stage := .investigating }
  | .plan, .investigating => some { d with stage := .planned }
  | .arbitrate, .planned => some { d with stage := .arbitrating }
  | .accept, .arbitrating =>
      some { d with stage := .accepted, revision := d.revision + 1 }
  | .reject, .proposed => some { d with stage := .rejected, revision := d.revision + 1 }
  | .reject, .investigating => some { d with stage := .rejected, revision := d.revision + 1 }
  | .reject, .planned => some { d with stage := .rejected, revision := d.revision + 1 }
  | .reject, .arbitrating => some { d with stage := .rejected, revision := d.revision + 1 }
  | .revoke, .accepted => some { d with stage := .revoked, revision := d.revision + 1 }
  | .revoke, .arbitrating => some { d with stage := .revoked, revision := d.revision + 1 }
  | _, _ => none


theorem accept_increments_revision (d d' : Decision)
    (h : d.step .accept = some d') : d'.revision = d.revision + 1 := by
  cases hs : d.stage <;> simp [Decision.step, hs] at h
  subst d'
  rfl

theorem reject_increments_revision (d d' : Decision)
    (h : d.step .reject = some d') : d'.revision = d.revision + 1 := by
  cases hs : d.stage <;> simp [Decision.step, hs] at h
  · subst d'; rfl
  · subst d'; rfl
  · subst d'; rfl
  · subst d'; rfl

theorem revoke_increments_revision (d d' : Decision)
    (h : d.step .revoke = some d') : d'.revision = d.revision + 1 := by
  cases hs : d.stage <;> simp [Decision.step, hs] at h
  · subst d'; rfl
  · subst d'; rfl



theorem accept_revision_gt (d d' : Decision)
    (h : d.step .accept = some d') : d.revision < d'.revision := by
  rw [accept_increments_revision d d' h]
  omega

theorem reject_revision_gt (d d' : Decision)
    (h : d.step .reject = some d') : d.revision < d'.revision := by
  rw [reject_increments_revision d d' h]
  omega

theorem revoke_revision_gt (d d' : Decision)
    (h : d.step .revoke = some d') : d.revision < d'.revision := by
  rw [revoke_increments_revision d d' h]
  omega


theorem investigate_preserves_revision (d d' : Decision)
    (h : d.step .investigate = some d') : d'.revision = d.revision := by
  cases hs : d.stage <;> simp [Decision.step, hs] at h
  subst d'
  rfl

theorem plan_preserves_revision (d d' : Decision)
    (h : d.step .plan = some d') : d'.revision = d.revision := by
  cases hs : d.stage <;> simp [Decision.step, hs] at h
  subst d'
  rfl

theorem arbitrate_preserves_revision (d d' : Decision)
    (h : d.step .arbitrate = some d') : d'.revision = d.revision := by
  cases hs : d.stage <;> simp [Decision.step, hs] at h
  subst d'
  rfl


theorem decision_step_revision_monotone (d d' : Decision) (a : DecisionAction)
    (h : d.step a = some d') : d.revision ≤ d'.revision := by
  cases a
  · rw [investigate_preserves_revision d d' h]; omega
  · rw [plan_preserves_revision d d' h]; omega
  · rw [arbitrate_preserves_revision d d' h]; omega
  · rw [accept_increments_revision d d' h]; omega
  · rw [reject_increments_revision d d' h]; omega
  · rw [revoke_increments_revision d d' h]; omega


theorem accept_requires_arbitrating (d d' : Decision)
    (h : d.step .accept = some d') : d.stage = .arbitrating := by
  cases hs : d.stage <;> simp [Decision.step, hs] at h ⊢

theorem reject_after_accept_none (d : Decision) (h : d.stage = .accepted) :
    d.step .reject = none := by
  simp [Decision.step, h]

theorem accept_after_reject_none (d : Decision) (h : d.stage = .rejected) :
    d.step .accept = none := by
  simp [Decision.step, h]

theorem revoke_after_reject_none (d : Decision) (h : d.stage = .rejected) :
    d.step .revoke = none := by
  simp [Decision.step, h]

theorem revoke_after_accept (d d' : Decision)
    (h : d.stage = .accepted) (hstep : d.step .revoke = some d') :
    d'.stage = .revoked := by
  simp [Decision.step, h] at hstep
  subst d'
  rfl

theorem decision_step_stage_mem (d : Decision) (a : DecisionAction)
    (d' : Decision) (_h : d.step a = some d') : d'.stage ∈ DecisionStage.all :=
  DecisionStage.mem_all d'.stage

/-- 所有业务状态都可达：给出每个状态的具体动作序列。 -/
def WorkTask.run (t : WorkTask) : List WorkAction → Option WorkTask
  | [] => some t
  | a :: rest => (t.step a).bind (fun t' => t'.run rest)

def Decision.run (d : Decision) : List DecisionAction → Option Decision
  | [] => some d
  | a :: rest => (d.step a).bind (fun d' => d'.run rest)


/-- 每个业务状态都有具体动作序列到达。 -/
theorem WorkStatus.all_reachable (s : WorkStatus) :
    ∃ (t0 t : WorkTask) (actions : List WorkAction),
      WorkTask.run t0 actions = some t ∧ t.status = s := by
  cases s
  · exact ⟨{}, {}, [], by simp [WorkTask.run]⟩
  · exact ⟨{}, { status := .ready }, [.activate], by simp [WorkTask.run, WorkTask.step]⟩
  · exact ⟨{}, { status := .running, epoch := 1 },
      [.activate, .start], by simp [WorkTask.run, WorkTask.step]⟩
  · exact ⟨{}, { status := .retrying, attempts := 1, epoch := 1 },
      [.activate, .start, .fail], by simp [WorkTask.run, WorkTask.step]⟩
  · exact ⟨{}, { status := .waiting }, [.activate, .wait], by simp [WorkTask.run, WorkTask.step]⟩
  · exact ⟨{}, { status := .succeeded, epoch := 1 },
      [.activate, .start, .succeed], by simp [WorkTask.run, WorkTask.step]⟩
  · exact ⟨{ maxAttempts := 1 }, { status := .failed, attempts := 1, maxAttempts := 1, epoch := 1 },
      [.activate, .start, .fail], by simp [WorkTask.run, WorkTask.step]⟩
  · exact ⟨{}, { status := .blocked }, [.activate, .block], by simp [WorkTask.run, WorkTask.step]⟩
  · exact ⟨{}, { status := .cancelled }, [.activate, .cancel], by simp [WorkTask.run, WorkTask.step]⟩
  · exact ⟨{}, { status := .rejected }, [.activate, .reject], by simp [WorkTask.run, WorkTask.step]⟩

theorem reachable_pending :
    ∃ t, WorkTask.run {} [] = some t ∧ t.status = .pending := by
  simp [WorkTask.run]

theorem reachable_ready :
    ∃ t, WorkTask.run {} [.activate] = some t ∧ t.status = .ready := by
  simp [WorkTask.run, WorkTask.step]

theorem reachable_running :
    ∃ t, WorkTask.run {} [.activate, .start] = some t ∧ t.status = .running := by
  simp [WorkTask.run, WorkTask.step]

theorem reachable_retrying :
    ∃ t, WorkTask.run {} [.activate, .start, .fail] = some t ∧ t.status = .retrying := by
  simp [WorkTask.run, WorkTask.step]

theorem reachable_succeeded :
    ∃ t, WorkTask.run {} [.activate, .start, .succeed] = some t ∧ t.status = .succeeded := by
  simp [WorkTask.run, WorkTask.step]

theorem reachable_waiting :
    ∃ t, WorkTask.run {} [.activate, .wait] = some t ∧ t.status = .waiting := by
  simp [WorkTask.run, WorkTask.step]

theorem reachable_failed :
    ∃ t, WorkTask.run { maxAttempts := 1 } [.activate, .start, .fail] = some t ∧
      t.status = .failed := by
  simp [WorkTask.run, WorkTask.step]

theorem reachable_blocked :
    ∃ t, WorkTask.run {} [.activate, .block] = some t ∧ t.status = .blocked := by
  simp [WorkTask.run, WorkTask.step]

theorem reachable_cancelled :
    ∃ t, WorkTask.run {} [.activate, .cancel] = some t ∧ t.status = .cancelled := by
  simp [WorkTask.run, WorkTask.step]

theorem reachable_rejected :
    ∃ t, WorkTask.run {} [.activate, .reject] = some t ∧ t.status = .rejected := by
  simp [WorkTask.run, WorkTask.step]

theorem reachable_proposed :
    ∃ d, Decision.run {} [] = some d ∧ d.stage = .proposed := by
  simp [Decision.run]

theorem reachable_investigating :
    ∃ d, Decision.run {} [.investigate] = some d ∧ d.stage = .investigating := by
  simp [Decision.run, Decision.step]

theorem reachable_decision_rejected :
    ∃ d, Decision.run {} [.reject] = some d ∧ d.stage = .rejected := by
  simp [Decision.run, Decision.step]

theorem reachable_planned :
    ∃ d, Decision.run {} [.investigate, .plan] = some d ∧ d.stage = .planned := by
  simp [Decision.run, Decision.step]

theorem reachable_arbitrating :
    ∃ d, Decision.run {} [.investigate, .plan, .arbitrate] = some d ∧ d.stage = .arbitrating := by
  simp [Decision.run, Decision.step]

theorem reachable_accepted :
    ∃ d, Decision.run {} [.investigate, .plan, .arbitrate, .accept] = some d ∧ d.stage = .accepted := by
  simp [Decision.run, Decision.step]

theorem reachable_revoked :
    ∃ d, Decision.run {} [.investigate, .plan, .arbitrate, .accept, .revoke] = some d ∧ d.stage = .revoked := by
  simp [Decision.run, Decision.step]


/-- 每个决策阶段都有具体动作序列到达。 -/
theorem DecisionStage.all_reachable (s : DecisionStage) :
    ∃ (d0 d : Decision) (actions : List DecisionAction),
      Decision.run d0 actions = some d ∧ d.stage = s := by
  cases s
  · exact ⟨{}, {}, [], by simp [Decision.run]⟩
  · exact ⟨{}, { stage := .investigating }, [.investigate],
      by simp [Decision.run, Decision.step]⟩
  · exact ⟨{}, { stage := .planned }, [.investigate, .plan],
      by simp [Decision.run, Decision.step]⟩
  · exact ⟨{}, { stage := .arbitrating }, [.investigate, .plan, .arbitrate],
      by simp [Decision.run, Decision.step]⟩
  · exact ⟨{}, { stage := .accepted, revision := 1 },
      [.investigate, .plan, .arbitrate, .accept],
      by simp [Decision.run, Decision.step]⟩
  · exact ⟨{}, { stage := .rejected, revision := 1 }, [.reject],
      by simp [Decision.run, Decision.step]⟩
  · exact ⟨{}, { stage := .revoked, revision := 2 },
      [.investigate, .plan, .arbitrate, .accept, .revoke],
      by simp [Decision.run, Decision.step]⟩

theorem decision_run_revision_monotone (d d' : Decision)
    (actions : List DecisionAction)
    (h : d.run actions = some d') :
    d.revision ≤ d'.revision := by
  induction actions generalizing d with
  | nil =>
      simp [Decision.run] at h
      subst h
      omega
  | cons a rest ih =>
      unfold Decision.run at h
      cases hs : d.step a with
      | none => simp [hs] at h
      | some d1 =>
          simp [hs] at h
          have h1 := decision_step_revision_monotone d d1 a hs
          have h2 := ih d1 h
          omega



theorem WorkTask.run_status_mem (t : WorkTask) (actions : List WorkAction)
    (t' : WorkTask) (_h : t.run actions = some t') :
    t'.status ∈ WorkStatus.all :=
  WorkStatus.mem_all t'.status

theorem Decision.run_stage_mem (d : Decision) (actions : List DecisionAction)
    (d' : Decision) (_h : d.run actions = some d') :
    d'.stage ∈ DecisionStage.all :=
  DecisionStage.mem_all d'.stage

end Harness.Workflow
