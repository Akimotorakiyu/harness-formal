import Harness.Unified

/-!
# 事件级 finish 与公平→board 细化

`board_finish_eq_claim_complete` 只证明 board 状态等价；本文件补：

1. `finishWithEvents`：finish 同时追加 `claimed` + `completed` 两条事件；
2. `finishWithEvents_task`：它和 `Board.finish` 的任务状态一致；
3. `fair_tick_refines_boardSteps`：`fairSystem` 的每一步可分解为 board 的
   claim + complete 两步。
-/

namespace Harness.Refinement

open Harness.Unified
open Harness.Orchestration (AgentId)

abbrev OTask := Harness.Orchestration.Task

/-- 带事件提交的 `finish`：在 `finish` 的结果上追加 claim + complete 两条事件。 -/
noncomputable def finishWithEvents (b : Board) (id : Nat) (a : AgentId)
    (t : OTask) (_ht : b.task id = some t) (h : t.canClaim a) : Board :=
  let b' := b.finish id a
  let b1 := boardCommit b' (.claim id a)
  boardCommit b1 (.complete id a (t.claim a h).epoch (t.claim a h).token true)

/-- 事件级结果：原事件 ++ claim ++ complete。 -/
theorem finishWithEvents_events (b : Board) (id : Nat) (a : AgentId)
    (t : OTask) (_ht : b.task id = some t) (h : t.canClaim a) :
    (finishWithEvents b id a t _ht h).events =
      b.events ++ [BoardEvent.claimed id a, BoardEvent.completed id a true] := by
  unfold finishWithEvents
  simp [boardCommit, Board.finish, Board.set, _ht, h, BoardEvent.ofCmd, List.append_assoc]

/-- 事件提交不改变任务状态：`finishWithEvents` 的任务投影等于 `Board.finish`。 -/
theorem finishWithEvents_task (b : Board) (id : Nat) (a : AgentId)
    (t : OTask) (ht : b.task id = some t) (h : t.canClaim a) :
    (finishWithEvents b id a t ht h).task = (b.finish id a).task := by
  unfold finishWithEvents
  simp [boardCommit]


/-! ## 跨层：board 的 claim/complete/expire 投影到 Task -/

/-- board claim 在 `id` 上的投影等于 Task 的 claim。 -/
theorem board_claim_refines_task (b : Board) (id : Nat) (a : AgentId) (t : OTask)
    (ht : b.task id = some t) (h : t.canClaim a) :
    (boardStep b () (.claim id a)).map (fun p => p.1.task id) =
      some (some (t.claim a h)) := by
  rw [board_claim_step b id a t ht h]
  simp [Board.set_same]

/-- board complete 在 `id` 上的投影等于 Task 的 complete。 -/
theorem board_complete_refines_task (b : Board) (id : Nat) (a : AgentId)
    (epoch token : Nat) (ok : Bool) (t t' : OTask) (ht : b.task id = some t)
    (hcomp : t.complete a epoch token ok = some t') :
    (boardStep b () (.complete id a epoch token ok)).map (fun p => p.1.task id) =
      some (some t') := by
  simp [boardStep, ht, hcomp, Board.set_same]

/-- board expire 在 `id` 上的投影等于 Task 的 expire。 -/
theorem board_expire_refines_task (b : Board) (id : Nat) (t : OTask)
    (ht : b.task id = some t) (hstate : t.state = .claimed) :
    (boardStep b () (.expire id)).map (fun p => p.1.task id) =
      some (some t.expire) := by
  rw [board_expire_step b id t ht hstate]
  simp [Board.set_same]

/-- `fairSystem` 的一次 tick 可细化为 board 的合法 claim + complete 两步。 -/
theorem fair_tick_refines_boardSteps (s : FairState) (id : Nat) (rest : List Nat)
    (t : OTask) (hp : s.pending = id :: rest) (ht : s.board.task id = some t)
    (hc : t.canClaim 0) :
    fairSystem.tick s =
        some ({ board := s.board.finish id 0, pending := rest }, .claim id 0) ∧
      ∃ b1,
        boardStep s.board () (.claim id 0) = some (b1, ()) ∧
        boardStep b1 () (.complete id 0 (t.claim 0 hc).epoch (t.claim 0 hc).token true) =
          some (s.board.finish id 0, ()) :=
  ⟨fair_tick s id rest t hp ht hc,
    (board_finish_eq_claim_complete s.board id 0 t ht hc).2⟩

/-- 公平系统的一步完成队首任务；其 board 投影是 `finish`。 -/
theorem fair_tick_board_projection (s : FairState) (id : Nat) (rest : List Nat)
    (t : OTask) (hp : s.pending = id :: rest) (ht : s.board.task id = some t)
    (hc : t.canClaim 0) :
    (fairSystem.tick s).map (fun p => p.1.board) = some (s.board.finish id 0) := by
  rw [fair_tick s id rest t hp ht hc]
  rfl

end Harness.Refinement
