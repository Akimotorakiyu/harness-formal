import Harness.Orchestration

/-! Orca 的编排设计：Run / Task / Dispatch / Message / Decision gate。

关键不变量：
- Dispatch 只能在 Task ready 时创建；
- `worker_done` 对同一 Dispatch 只接受一次；
- 过期的 Dispatch 不能完成当前 Task；
- 决策 gate 第一个决议生效；
- 消息 FIFO；peek 不消费；
- 没有退出证据时 stop 不结算，abandon 只 fence 不杀进程。
-/

namespace OrcaOrchestration

open Harness.Orchestration

structure Dispatch where
  dispatchId : Nat
  taskId : TaskId
  active : Bool := true
  doneReported : Bool := false
  outcome : Option Bool := none
  deriving Repr

/-- `worker_done` 必须匹配当前活跃 Dispatch，且只能报告一次。 -/
def workerDone (d : Dispatch) (id : Nat) (ok : Bool) : Option Dispatch :=
  if d.active ∧ !d.doneReported ∧ id = d.dispatchId then
    some { d with doneReported := true, outcome := some ok, active := false }
  else none

theorem worker_done_once (d d' : Dispatch) (id : Nat) (ok : Bool)
    (h : workerDone d id ok = some d') : workerDone d' id ok = none := by
  unfold workerDone at h ⊢
  split at h
  · simp at h
    subst h
    simp
  · simp at h

theorem stale_dispatch_rejected (d : Dispatch) (id : Nat) (ok : Bool)
    (h : id ≠ d.dispatchId) : workerDone d id ok = none := by
  simp [workerDone, h]

theorem inactive_dispatch_rejected (d : Dispatch) (id : Nat) (ok : Bool)
    (h : d.active = false) : workerDone d id ok = none := by
  simp [workerDone, h]

/-- 创建 Dispatch 需要 Task 的 claim 前置条件；Dispatch 显式携带其 Task id，
    不再硬编码。 -/
def dispatchTask (taskId : TaskId) (t : Task) (a : AgentId) (nextId : Nat)
    (h : t.canClaim a) : Task × Dispatch :=
  (t.claim a h, { dispatchId := nextId, taskId := taskId })

theorem dispatch_requires_ready (taskId : TaskId) (t : Task) (a : AgentId)
    (nextId : Nat) (h : t.canClaim a) :
    (dispatchTask taskId t a nextId h).1.state = .claimed := rfl

theorem dispatch_identifies_task (taskId : TaskId) (t : Task) (a : AgentId)
    (nextId : Nat) (h : t.canClaim a) :
    (dispatchTask taskId t a nextId h).2.taskId = taskId := rfl

/-- 没有 `worker_done` 的进程退出：Dispatch 失败，Task 回到 ready 或按熔断失败。 -/
def settleWithoutReport (t : Task) : TaskState :=
  if t.attempts + 1 < t.maxAttempts then .ready else .failed

theorem exit_without_report_fails_task (t : Task)
    (h : t.maxAttempts ≤ t.attempts + 1) : settleWithoutReport t = .failed := by
  simp [settleWithoutReport, h]

/-- 消息邮箱：check 取队首，peek 不消费。 -/
structure Mailbox where
  messages : List String := []

def Mailbox.peek (m : Mailbox) : List String := m.messages

def Mailbox.check (m : Mailbox) : Option (String × Mailbox) :=
  match m.messages with
  | [] => none
  | msg :: rest => some (msg, { messages := rest })

theorem check_fifo (msg : String) (rest : List String) :
    (Mailbox.check { messages := msg :: rest }).map Prod.fst = some msg := rfl

theorem peek_unchanged_after_check (m : Mailbox) (msg : String) (m' : Mailbox)
    (h : m.check = some (msg, m')) : m.peek = msg :: m'.peek := by
  cases hm : m.messages with
  | nil => simp [Mailbox.check, hm] at h
  | cons x xs =>
      simp [Mailbox.check, Mailbox.peek, hm] at h ⊢
      obtain ⟨rfl, rfl⟩ := h
      simp

/-- 决策 gate：第一个决议生效。 -/
def gate : Gate := {}

theorem gate_first_resolution (v : Bool) :
    (gate.resolve v).map (fun g => g.resolution) = some (some v) :=
  gate_first_wins gate v rfl

theorem gate_conflict (v w : Bool) (h : v ≠ w) :
    ({ resolution := some v } : Gate).resolve w = none :=
  gate_conflict_rejected { resolution := some v } v w rfl h

/-- 无退出证据时 stop 不结算；abandon 只 fence，不杀进程。 -/
structure Worker where
  alive : Bool := true
  reported : Bool := false
  fenced : Bool := false

def stop (w : Worker) (exitProven : Bool) : Option Worker :=
  if exitProven then some { w with alive := false } else none

def abandon (w : Worker) : Worker := { w with fenced := true }

theorem stop_unknown_keeps_alive (w : Worker) (_h : w.alive = true) :
    stop w false = none := by
  simp [stop]

theorem abandon_does_not_kill (w : Worker) : (abandon w).alive = w.alive := rfl

theorem abandon_fences (w : Worker) : (abandon w).fenced = true := rfl

/-- 只有未被 fence 的 worker 才能提交 `worker_done`。 -/
def workerDoneFrom (w : Worker) (d : Dispatch) (id : Nat) (ok : Bool) : Option Dispatch :=
  if w.fenced then none else workerDone d id ok

theorem fenced_worker_cannot_complete (w : Worker) (d : Dispatch) (id : Nat) (ok : Bool) :
    workerDoneFrom (abandon w) d id ok = none := by
  simp [workerDoneFrom, abandon]

/-- 取消 Dispatch：与 abandon 一致，进程保持存活，但不再接受完成。 -/
def Dispatch.cancel (d : Dispatch) : Dispatch := { d with active := false }

theorem cancel_rejects_completion (d : Dispatch) (id : Nat) (ok : Bool) :
    workerDone d.cancel id ok = none := by
  simp [Dispatch.cancel, workerDone]

end OrcaOrchestration
