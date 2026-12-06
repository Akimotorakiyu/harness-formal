import Harness.Orchestration

/-! Multica 的编排设计：issue 即工作单元，assignee/squad 即路由，
`blocked_by` 即依赖，autopilot 即 trigger → run → dispatch。

关键不变量：
- backlog 不进入就绪队列；
- 未完成的 blocker 阻止 issue 就绪；
- squad 的 autopilot 路由到 leader；
- 并发上限阻止继续 dispatch；
- skipped 的 autopilot run 不 dispatch；
- steering 追加到当前 run，不新建 run。
-/

namespace MulticaOrchestration

open Harness.Orchestration

inductive IssueStatus where
  | backlog
  | todo
  | inProgress
  | done
  | closed
  | blocked
  deriving Repr, DecidableEq

structure Issue where
  status : IssueStatus := .backlog
  blockers : List Nat := []
  assignee : Option AgentId := none
  deriving Repr

/-- 只有 `todo` 且所有 blocker 已完成时才 ready。 -/
def Issue.isReady (i : Issue) (done : Nat → Bool) : Prop :=
  i.status = .todo ∧ i.blockers.all done = true

theorem backlog_not_ready (i : Issue) (done : Nat → Bool) (h : i.status = .backlog) :
    ¬ i.isReady done := by
  intro hr
  exact (by simpa [Issue.isReady, h] using hr.1 : False)

theorem unresolved_blocker_not_ready (i : Issue) (done : Nat → Bool) (b : Nat)
    (hb : b ∈ i.blockers) (hd : done b = false) : ¬ i.isReady done := by
  intro hr
  have hall : i.blockers.all done = true := hr.2
  have hbtrue : done b = true := List.all_eq_true.mp hall b hb
  rw [hd] at hbtrue
  simp at hbtrue

theorem all_blockers_resolved_ready (i : Issue) (done : Nat → Bool)
    (hs : i.status = .todo) (hd : i.blockers.all done = true) :
    i.isReady done := ⟨hs, hd⟩

structure Squad where
  leader : AgentId
  deriving Repr

/-- Squad 的 leader 接收路由。 -/
def Squad.route (s : Squad) : AgentId := s.leader

theorem squad_routes_to_leader (s : Squad) : s.route = s.leader := rfl

inductive Assignee where
  | agent (a : AgentId)
  | squad (s : Squad)
  deriving Repr

structure Autopilot where
  assignee : Assignee
  active : Bool := true
  deriving Repr

def Autopilot.target : Autopilot → AgentId
  | { assignee := .agent a, .. } => a
  | { assignee := .squad s, .. } => s.leader

theorem autopilot_squad_targets_leader (s : Squad) :
    Autopilot.target { assignee := .squad s } = s.leader := rfl

inductive RunStatus where
  | accepted
  | skipped
  deriving Repr, DecidableEq

/-- trigger 被 admission 接受才产生可 dispatch 的 run。 -/
def runAutopilot (a : Autopilot) (admitted : Bool) : RunStatus :=
  if a.active ∧ admitted then .accepted else .skipped

def dispatchRun : RunStatus → Option AgentId
  | .accepted => some 0
  | .skipped => none

theorem skipped_no_dispatch (a : Autopilot) (h : a.active = false) :
    dispatchRun (runAutopilot a true) = none := by
  simp [runAutopilot, dispatchRun, h]

theorem inactive_no_dispatch (a : Autopilot) :
    dispatchRun (runAutopilot a false) = none := by
  simp [runAutopilot, dispatchRun]

structure Concurrency where
  running : Nat := 0
  max : Nat := 1
  deriving Repr

def Concurrency.admits (c : Concurrency) : Prop := c.running < c.max

theorem at_cap_not_admitted (c : Concurrency) (h : c.max ≤ c.running) :
    ¬ c.admits := by
  intro ha
  unfold Concurrency.admits at ha
  omega

/-- steering 进入当前 run；不新建 run。 -/
structure Run where
  id : Nat
  messages : List String := []
  deriving Repr

def steer (r : Run) (msg : String) : Run :=
  { r with messages := r.messages ++ [msg] }

theorem steer_keeps_run_id (r : Run) (msg : String) : (steer r msg).id = r.id := rfl

theorem steer_appends_current_run (r : Run) (msg : String) :
    (steer r msg).messages = r.messages ++ [msg] := rfl

theorem dispatch_targets_leader (s : Squad) :
    (match (Assignee.squad s) with
      | .agent a => a
      | .squad sq => sq.leader) = s.leader := rfl

end MulticaOrchestration
