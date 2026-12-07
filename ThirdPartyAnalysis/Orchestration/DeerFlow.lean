import Harness.Unified

open Classical

/-!
# DeerFlow 的编排设计

对应 `bytedance/deer-flow` 2.0 的两层编排：

1. **Lead → subagents**：`SubagentExecutionCapacity` 的准入队列；
   `SubagentLimitMiddleware` 的并发/总配额截断；delegation ledger 的身份去重。
2. **Durable coordination**：batch `depends_on`；Coordinator 1–8 个计划任务、
   依赖顺序、已接受决策不可变；task epoch 取消围栏；子任务全成功才结算根任务。
3. **状态契约**：五类终态、`completed` 才带结果、非 completed 带错误、
   `stop_reason` 是附加字段而不是状态。

这里只形式化结构不变量，不覆盖 Python/LangGraph 真实运行时。
-/

namespace DeerFlowOrchestration

open Harness.Orchestration

/-! ## 1. 子 agent 容量队列 -/

structure Capacity where
  maxRunning : Nat
  maxQueued : Nat
  running : Nat := 0
  queue : List Nat := []
  rejectWhenFull : Bool := false
  deriving Repr

def Capacity.wf (c : Capacity) : Prop :=
  c.running ≤ c.maxRunning ∧ c.queue.length ≤ c.maxQueued

/-- 有空槽就直接运行；否则按 `reject` / 队列上限入队。 -/
def Capacity.admit (c : Capacity) (id : Nat) : Option Capacity :=
  if c.running < c.maxRunning then
    some { c with running := c.running + 1 }
  else if c.rejectWhenFull || c.maxQueued ≤ c.queue.length then
    none
  else
    some { c with queue := c.queue ++ [id] }

/-- 释放：有 waiter 时把槽位转给队首，running 不变；否则 running 减一。 -/
def Capacity.release (c : Capacity) : Option Capacity :=
  match c.queue with
  | [] =>
      if 0 < c.running then some { c with running := c.running - 1 } else none
  | _ :: rest =>
      some { c with queue := rest }

theorem Capacity.admit_wf (c c' : Capacity) (id : Nat)
    (hwf : c.wf) (h : c.admit id = some c') : c'.wf := by
  unfold Capacity.admit at h
  by_cases hrun : c.running < c.maxRunning
  · simp [hrun] at h
    subst h
    constructor
    · simp
      omega
    · simpa using hwf.2
  · by_cases hfull : c.rejectWhenFull = true ∨ c.maxQueued ≤ c.queue.length
    · simp [hrun, hfull] at h
    · simp [hrun, hfull] at h
      subst h
      constructor
      · simpa using hwf.1
      · simp [List.length_append]
        have hlt : c.queue.length < c.maxQueued := by omega
        omega

theorem Capacity.release_wf (c c' : Capacity)
    (hwf : c.wf) (h : c.release = some c') : c'.wf := by
  cases hq : c.queue with
  | nil =>
      unfold Capacity.release at h
      simp [hq] at h
      obtain ⟨hpos, heq⟩ := h
      subst c'
      constructor
      · exact Nat.le_trans (Nat.sub_le _ _) hwf.1
      · simp
  | cons w ws =>
      unfold Capacity.release at h
      simp [hq] at h
      subst h
      constructor
      · simpa using hwf.1
      · simp
        have := hwf.2
        simp [hq] at this
        omega

theorem Capacity.admit_running_le (c c' : Capacity) (id : Nat)
    (hwf : c.wf) (h : c.admit id = some c') : c'.running ≤ c'.maxRunning :=
  (Capacity.admit_wf c c' id hwf h).1

theorem Capacity.admit_queued_le (c c' : Capacity) (id : Nat)
    (hwf : c.wf) (h : c.admit id = some c') : c'.queue.length ≤ c'.maxQueued :=
  (Capacity.admit_wf c c' id hwf h).2

theorem Capacity.release_fifo (c c' : Capacity) (w : Nat) (ws : List Nat)
    (hq : c.queue = w :: ws) (h : c.release = some c') :
    c'.queue = ws ∧ c'.running = c.running := by
  unfold Capacity.release at h
  rw [hq] at h
  simp at h
  subst h
  simp

/-! ## 2. 并发/总配额截断 -/

structure TaskCall where
  callId : String
  dispatchId : Option String
  deriving Repr, DecidableEq

/-- 保留前 `limit` 个 task 调用；其余丢弃。 -/
def truncateTasks (calls : List TaskCall) (limit : Nat) : List TaskCall :=
  calls.take limit

theorem truncate_length_le (calls : List TaskCall) (limit : Nat) :
    (truncateTasks calls limit).length ≤ limit := by
  simpa [truncateTasks] using Nat.min_le_left limit calls.length

theorem truncate_length_le_total (calls : List TaskCall) (limit total prior : Nat)
    (h : limit ≤ total - prior) :
    (truncateTasks calls limit).length ≤ total - prior :=
  Nat.le_trans (truncate_length_le calls limit) h

/-- 总配额耗尽时，剩余总数为 0，截断结果为空。 -/
theorem total_cap_exhausted (calls : List TaskCall) (maxConcurrent maxTotal prior : Nat)
    (h : maxTotal ≤ prior) :
    truncateTasks calls (min maxConcurrent (maxTotal - prior)) = [] := by
  have hzero : maxTotal - prior = 0 := Nat.sub_eq_zero_of_le h
  simp [truncateTasks, hzero]

/-- 一次 delegation 的身份：run + call id + 发出它的 AIMessage。 -/
structure Delegation where
  runId : String
  callId : String
  dispatchId : Option String
  deriving Repr

def Delegation.key (d : Delegation) : String × String × Option String :=
  (d.runId, d.callId, d.dispatchId)

/-- 同一个 call id 出现在不同 AIMessage 中是两次 delegation。 -/
theorem same_call_different_dispatch_distinct (d₁ d₂ : Delegation)
    (h : d₁.dispatchId ≠ d₂.dispatchId) : d₁.key ≠ d₂.key := by
  intro heq
  have hthird := congrArg (fun p : String × String × Option String => p.2.2) heq
  simp [Delegation.key] at hthird
  exact h hthird

/-! ## 3. Batch `depends_on` -/

inductive BatchStatus where
  | waiting
  | running
  | succeeded
  | failed
  | cancelled
  deriving Repr, DecidableEq

structure BatchItem where
  key : String
  dependsOn : List String := []
  status : BatchStatus := .waiting
  deriving Repr

structure Batch where
  items : List BatchItem
  rank : String → Nat

def Batch.item (b : Batch) (key : String) : Option BatchItem :=
  b.items.find? (fun i => i.key == key)

/-- 所有依赖都已完成。 -/
def Batch.depsDone (b : Batch) (i : BatchItem) : Prop :=
  ∀ dep ∈ i.dependsOn, ∃ d, b.item dep = some d ∧ d.status = .succeeded

def Batch.ready (b : Batch) (i : BatchItem) : Prop :=
  i.status = .waiting ∧ b.depsDone i

/-- 失败的依赖不会让 item 就绪。 -/
theorem failed_dep_not_ready (b : Batch) (i d : BatchItem) (dep : String)
    (hd : b.item dep = some d) (hdep : dep ∈ i.dependsOn)
    (hstatus : d.status = .failed) : ¬ b.ready i := by
  intro hr
  have hdone := hr.2 dep hdep
  obtain ⟨d', hd', hs⟩ := hdone
  rw [hd] at hd'
  injection hd' with heq
  subst d'
  rw [hstatus] at hs
  cases hs

/-- 等待依赖的 item 不占运行槽位。 -/
theorem waiting_not_running (b : Batch) (i : BatchItem) (h : b.ready i) :
    i.status ≠ .running := by
  intro hr
  rw [h.1] at hr
  cases hr

/-- batch 的依赖边必须指向更小 rank 的 item。 -/
def Batch.depsRanked (b : Batch) : Prop :=
  ∀ i ∈ b.items, ∀ dep ∈ i.dependsOn,
    ∃ j ∈ b.items, j.key = dep ∧ b.rank dep < b.rank i.key

/-- 若每个非空依赖链都沿 rank 严格下降，则不存在依赖环。 -/
theorem deps_rank_no_self_loop (b : Batch) (hrank : Batch.depsRanked b)
    (i : BatchItem) (hi : i ∈ b.items) (hdep : i.key ∈ i.dependsOn) : False := by
  obtain ⟨j, _, hkey, hlt⟩ := hrank i hi i.key hdep
  exact Nat.lt_irrefl _ hlt

/-! ## 4. Coordinator 计划与已接受决策 -/

structure PlannedTask where
  key : String
  dependsOn : List String := []
  deriving Repr, DecidableEq

def plannedKeys (tasks : List PlannedTask) : List String :=
  tasks.map (fun t : PlannedTask => t.key)

def depsEarlier (tasks : List PlannedTask) : Prop :=
  ∀ t ∈ tasks, ∀ dep ∈ t.dependsOn,
    (plannedKeys tasks).idxOf dep < (plannedKeys tasks).idxOf t.key

def depsPresent (tasks : List PlannedTask) : Prop :=
  ∀ t ∈ tasks, ∀ dep ∈ t.dependsOn, dep ∈ plannedKeys tasks

def validDecision (tasks : List PlannedTask) : Prop :=
  1 ≤ tasks.length ∧ tasks.length ≤ 8 ∧
  (plannedKeys tasks).Nodup ∧ depsPresent tasks ∧ depsEarlier tasks

theorem decision_bounded (tasks : List PlannedTask) (h : validDecision tasks) :
    tasks.length ≤ 8 :=
  h.2.1

theorem decision_nonempty (tasks : List PlannedTask) (h : validDecision tasks) :
    1 ≤ tasks.length :=
  h.1

theorem decision_deps_earlier (tasks : List PlannedTask) (h : validDecision tasks) :
    depsEarlier tasks :=
  h.2.2.2.2

theorem decision_no_self_dependency (tasks : List PlannedTask) (h : validDecision tasks)
    (t : PlannedTask) (ht : t ∈ tasks) : t.key ∉ t.dependsOn := by
  intro hself
  have hlt := decision_deps_earlier tasks h t ht t.key hself
  exact Nat.lt_irrefl _ hlt

/-- 已接受的 decision 只提交一次；相同重试幂等，不同内容冲突。 -/
structure DecisionState where
  accepted : Option (List PlannedTask) := none
  deriving Repr

/-- 提交会拒绝不满足 `validDecision` 的计划（1–8 个任务、key 唯一、依赖存在且更早）。 -/
noncomputable def DecisionState.submit (s : DecisionState) (tasks : List PlannedTask) :
    Option (DecisionState × Bool) :=
  if ¬ validDecision tasks then none
  else
    match s.accepted with
    | none => some ({ accepted := some tasks }, true)
    | some old =>
        if old = tasks then some (s, false) else none

/-- 非法计划不会被接受，状态不变。 -/
theorem submit_rejects_invalid (s : DecisionState) (tasks : List PlannedTask)
    (hv : ¬ validDecision tasks) :
    s.submit tasks = none := by
  simp [DecisionState.submit, hv]

/-- 首次提交合法计划会把它写入状态并返回 `true`。 -/
theorem submit_first (s : DecisionState) (tasks : List PlannedTask)
    (h : s.accepted = none) (hv : validDecision tasks) :
    (s.submit tasks).map (fun p => p.1.accepted) = some (some tasks) := by
  simp [DecisionState.submit, h, hv]

/-- 相同合法计划的重试是幂等的，不产生第二份接受记录。 -/
theorem submit_same_idempotent (s : DecisionState) (tasks : List PlannedTask)
    (h : s.accepted = some tasks) (hv : validDecision tasks) :
    s.submit tasks = some (s, false) := by
  simp [DecisionState.submit, h, hv]

/-- 内容不同的后续计划与已接受计划冲突，被拒绝。 -/
theorem submit_different_conflict (s : DecisionState) (old new : List PlannedTask)
    (h : s.accepted = some old) (hne : old ≠ new) :
    s.submit new = none := by
  by_cases hv : validDecision new
  · simp [DecisionState.submit, h, hv, hne]
  · simp [DecisionState.submit, hv]

/-- 被接受的计划一定满足 `validDecision`。 -/
theorem submit_accepts_only_valid (s s' : DecisionState) (tasks : List PlannedTask)
    (h : s.submit tasks = some (s', true)) :
    validDecision tasks := by
  by_cases hv : validDecision tasks
  · exact hv
  · rw [submit_rejects_invalid s tasks hv] at h
    cases h

/-- 根 Coordinator 只有在当前 decision 的所有子任务成功时才成功；
空计划没有可结算的子任务，不能算成功。 -/
def rootOutcome (children : List BatchStatus) : BatchStatus :=
  match children with
  | [] => .failed
  | _ => if children.all (fun s => s == .succeeded) then .succeeded else .failed

theorem rootOutcome_nil : rootOutcome [] = .failed := rfl

theorem root_success_requires_all (children : List BatchStatus)
    (h : rootOutcome children = .succeeded) :
    children ≠ [] ∧ ∀ s ∈ children, s = .succeeded := by
  cases children with
  | nil => simp [rootOutcome] at h
  | cons c cs =>
      refine ⟨by simp, ?_⟩
      intro s hs
      have hall : (c :: cs).all (fun s => s == .succeeded) = true := by
        simp only [rootOutcome] at h
        split at h
        · assumption
        · simp at h
      have := List.all_eq_true.mp hall s hs
      simpa using this

/-! ## 5. 取消围栏与状态契约 -/

structure CoordTask where
  epoch : Nat := 0
  status : BatchStatus := .running
  deriving Repr

def CoordTask.cancel (t : CoordTask) : CoordTask :=
  { t with epoch := t.epoch + 1, status := .cancelled }

def CoordTask.complete (t : CoordTask) (epoch : Nat) : Option CoordTask :=
  if t.status = .running ∧ t.epoch = epoch then
    some { t with status := .succeeded }
  else none

theorem stale_epoch_complete_rejected (t : CoordTask) (epoch : Nat)
    (h : t.epoch ≠ epoch) : t.complete epoch = none := by
  simp [CoordTask.complete, h]

theorem cancel_fences_old_epoch (t : CoordTask) :
    t.cancel.complete t.epoch = none := by
  simp [CoordTask.cancel, CoordTask.complete]

inductive SubagentStatus where
  | completed
  | failed
  | cancelled
  | timedOut
  | pollingTimedOut
  deriving Repr, DecidableEq

inductive StopReason where
  | tokenCapped
  | turnCapped
  | loopCapped
  | modelLengthCapped
  | modelStreamInterrupted
  deriving Repr, DecidableEq

structure SubagentResult where
  status : SubagentStatus
  result : Option String := none
  error : Option String := none
  stopReason : Option StopReason := none
  deriving Repr

def SubagentResult.valid (r : SubagentResult) : Prop :=
  (r.status = .completed → r.error = none) ∧
  (r.status ≠ .completed → r.result = none ∧ r.error ≠ none)

theorem completed_has_no_error (r : SubagentResult) (h : r.valid)
    (hs : r.status = .completed) : r.error = none :=
  h.1 hs

theorem noncompleted_has_no_result (r : SubagentResult) (h : r.valid)
    (hs : r.status ≠ .completed) : r.result = none :=
  (h.2 hs).1

theorem noncompleted_has_error (r : SubagentResult) (h : r.valid)
    (hs : r.status ≠ .completed) : r.error ≠ none :=
  (h.2 hs).2

/-- `max_turns_reached` 只做历史读侧归一化，不是新的状态值。 -/
def normalizeLegacyStatus (s : String) : Option StopReason :=
  if s = "max_turns_reached" then some .turnCapped else none

theorem legacy_max_turns_is_stop_reason :
    normalizeLegacyStatus "max_turns_reached" = some .turnCapped := by
  simp [normalizeLegacyStatus]

end DeerFlowOrchestration
