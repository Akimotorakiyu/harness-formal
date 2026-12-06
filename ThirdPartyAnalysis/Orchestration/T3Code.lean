import Harness.Orchestration

/-! T3 Code 的编排设计：控制平面、delegated subagent、权限继承、
停止级联、event-sourced orchestrator、handoff 预算。

关键不变量：
- delegated subagent 的权限不得超过父 thread；
- 停止父 thread 会停止被纳入其取消集合的 subagent；
- ack 表示 intent 已提交；effect 必须发生在 commit 之后；
- provider turn 结束（run completed）可以先于 checkpoint 提交；
- handoff 历史不超过 cap，新 prompt 不被历史预算截断。
-/

namespace T3CodeOrchestration

open Harness.Orchestration

structure Thread where
  id : Nat
  permission : Grant
  stopped : Bool := false
  deriving Repr

/-- 用一个显式的取消集合停止线程；用于建模父线程停止时的级联。 -/
def stopAll (ts : List Thread) (ids : List Nat) : List Thread :=
  ts.map (fun t => if t.id ∈ ids then { t with stopped := true } else t)

theorem stopAll_marks (ts : List Thread) (ids : List Nat) (t : Thread)
    (ht : t ∈ ts) (hid : t.id ∈ ids) :
    ∃ t' ∈ stopAll ts ids, t'.id = t.id ∧ t'.stopped = true := by
  refine ⟨{ t with stopped := true }, ?_, rfl, rfl⟩
  unfold stopAll
  exact List.mem_map.mpr ⟨t, ht, by simp [hid]⟩

/-- 父线程停止时，父与子都在取消集合中，因此都被标记 stopped。 -/
theorem stop_parent_and_child (p c : Thread) :
    (∃ p' ∈ stopAll [p, c] [p.id, c.id], p'.id = p.id ∧ p'.stopped = true) ∧
    (∃ c' ∈ stopAll [p, c] [p.id, c.id], c'.id = c.id ∧ c'.stopped = true) := by
  constructor
  · exact stopAll_marks [p, c] [p.id, c.id] p (by simp) (by simp)
  · exact stopAll_marks [p, c] [p.id, c.id] c (by simp) (by simp)

/-- 委派创建的子线程权限必须在父权限之内。 -/
def delegate (parent : Thread) (childId : Nat) (perm : Grant)
    (_h : perm.le parent.permission) : Thread :=
  { id := childId, permission := perm, stopped := false }

theorem delegated_permission_subset (parent : Thread) (childId : Nat) (perm : Grant)
    (h : perm.le parent.permission) :
    (delegate parent childId perm h).permission.le parent.permission := h

theorem delegated_permission_read (parent : Thread) (childId : Nat) (perm : Grant)
    (h : perm.le parent.permission) :
    (delegate parent childId perm h).permission.read = true → parent.permission.read = true :=
  (child_permission_subset h).1

/-- 控制平面的命令提交：ack 只表示 intent 已提交。 -/
def emptyJournal : Journal := {}

theorem t3_ack_after_commit (c : Command) :
    (emptyJournal.commit c).acked c :=
  commit_acked emptyJournal c

theorem t3_effect_requires_commit (c : Command) (j' : Journal)
    (h : emptyJournal.applyEffect c = some j') : emptyJournal.acked c :=
  apply_effect_requires_commit emptyJournal c j' h

/-- provider turn 完成与 checkpoint 提交是两个里程碑。 -/
inductive RunStatus where
  | running
  | completed
  deriving Repr, DecidableEq

inductive CheckpointStatus where
  | pending
  | committed
  deriving Repr, DecidableEq

structure Run where
  providerDone : Bool := false
  checkpointDone : Bool := false
  deriving Repr

def Run.status (r : Run) : RunStatus :=
  if r.providerDone then .completed else .running

def Run.checkpoint (r : Run) : CheckpointStatus :=
  if r.checkpointDone then .committed else .pending

/-- run 可以先 completed，而 checkpoint 仍 pending。 -/
theorem run_completed_checkpoint_pending :
    Run.status { providerDone := true, checkpointDone := false } = .completed ∧
    Run.checkpoint { providerDone := true, checkpointDone := false } = .pending := by
  constructor <;> rfl

/-- handoff 的历史转移受 cap 限制，新 prompt 不在历史预算内。 -/
theorem handoff_within_cap (cap history promptTokens : Nat) :
    (handoff cap history promptTokens).1 ≤ cap :=
  handoff_history_le_cap cap history promptTokens

theorem handoff_preserves_new_prompt (cap history promptTokens : Nat) :
    (handoff cap history promptTokens).2.1 = promptTokens :=
  handoff_prompt_unchanged cap history promptTokens

/-- 切换 provider 时仍然使用同一个 cap。 -/
theorem provider_switch_uses_cap (cap history promptTokens : Nat) :
    (handoff cap history promptTokens).2.2 = cap := rfl

end T3CodeOrchestration
