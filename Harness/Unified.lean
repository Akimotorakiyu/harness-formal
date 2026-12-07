import Harness.Framework
import Harness.Orchestration

/-!
# 统一的 Agent / Orchestrator System

把单 agent 与编排统一成同一个守卫式、带线性凭证的状态机：

```text
System (S C Cmd Cap)
  view   : S → C
  policy : C → Cmd
  current: S → Option Cap
  guard  : S → Cap → Cmd → Prop
  step   : S → Cap → Cmd → Option (S × Cap)
  commit : S → Cmd → S
  halt   : S → Cmd → Bool
```

- 单 agent：`Cap` 是隐式 turn token，`Cmd` 是工具调用。
- 编排：`Cap` 是 dispatch/lease/parent-run，`Cmd` 是 spawn/claim/complete/cancel。

本文件证明统一回路的基本定理，并给出 `Machine`（单 agent）与 `Task`（编排单元）
两个实例。
-/

namespace Harness.Unified

open Classical
open Harness
open Harness.Orchestration (AgentId TaskState)

abbrev OTask := Harness.Orchestration.Task

structure System (S C Cmd Cap : Type) where
  view : S → C
  policy : C → Cmd
  current : S → Option Cap
  guard : S → Cap → Cmd → Prop
  step : S → Cap → Cmd → Option (S × Cap)
  commit : S → Cmd → S
  halt : S → Cmd → Bool
  /-- `step` 成功时 `guard` 必须成立。 -/
  step_guard : ∀ s κ c s' κ', step s κ c = some (s', κ') → guard s κ c

/-- 一次 tick：取当前凭证、决策、执行、提交。没有凭证或 guard 失败则停。 -/
def System.tick (m : System S C Cmd Cap) (s : S) : Option (S × Cmd) :=
  match m.current s with
  | none => none
  | some κ =>
      let c := m.policy (m.view s)
      match m.step s κ c with
      | none => none
      | some (s', _) => some (m.commit s' c, c)

/-- fuel 驱动的统一回路。 -/
def System.run (m : System S C Cmd Cap) : Nat → S → S
  | 0, s => s
  | n + 1, s =>
      match m.tick s with
      | none => s
      | some (s', c) => if m.halt s' c then s' else m.run n s'

@[simp] theorem run_zero (m : System S C Cmd Cap) (s : S) : m.run 0 s = s := rfl

/-- 一步展开，便于在具体实例上改写。 -/
theorem System.run_succ (m : System S C Cmd Cap) (n : Nat) (s : S) :
    m.run (n + 1) s =
      (match m.tick s with
       | none => s
       | some (s', c) => if m.halt s' c then s' else m.run n s') := rfl

/-- 没有当前凭证时，一步停住。 -/
theorem run_stuck_no_cap (m : System S C Cmd Cap) (n : Nat) (s : S)
    (h : m.current s = none) : m.run (n + 1) s = s := by
  simp [System.run, System.tick, h]

/-- guard 失败时，一步停住。 -/
theorem run_stuck_guard (m : System S C Cmd Cap) (n : Nat) (s : S) (κ : Cap)
    (hc : m.current s = some κ)
    (hstep : m.step s κ (m.policy (m.view s)) = none) :
    m.run (n + 1) s = s := by
  simp [System.run, System.tick, hc, hstep]

/-- 一步 halt 后不再继续。 -/
theorem run_halted (m : System S C Cmd Cap) (n : Nat) (s : S) (s' : S) (c : Cmd)
    (htick : m.tick s = some (s', c)) (hhalt : m.halt s' c = true) :
    m.run (n + 1) s = s' := by
  simp [System.run, htick, hhalt]

/-- `step` 成功蕴含 guard：统一层的线性/守卫律。 -/
theorem step_implies_guard (m : System S C Cmd Cap) (s : S) (κ : Cap) (c : Cmd)
    (s' : S) (κ' : Cap) (h : m.step s κ c = some (s', κ')) :
    m.guard s κ c :=
  m.step_guard s κ c s' κ' h

/-! ## 实例 1：单 agent `Machine` -/

open Harness

/-- 把单 agent 回路嵌入统一 System：`Cap = Unit`，`Cmd = A`，`commit = id`。 -/
def machineToSystem (m : Machine S C A) : System S C A Unit where
  view s := m.view (m.adopt s)
  policy := m.policy
  current _ := some ()
  guard _ _ _ := True
  step s _ a := some (m.step (m.adopt s) a, ())
  commit s _ := s
  halt := m.halt
  step_guard := by intro s κ c s' κ' h; trivial

/-- 单 agent 的 `Machine.run` 与统一 `System.run` 完全一致（fuel 相同）。 -/
theorem Machine.run_eq_system (m : Machine S C A) :
    ∀ (n : Nat) (s : S), m.run n s = (machineToSystem m).run n s
  | 0, s => rfl
  | n + 1, s => by
      simp [Machine.run, System.run, System.tick, machineToSystem, Machine.tick]
      by_cases h : m.halt (m.step (m.adopt s) (m.policy (m.view (m.adopt s))))
          (m.policy (m.view (m.adopt s))) = true
      · simp [h]
      · simp [h, machineToSystem, Machine.run_eq_system m n]

/-! ## 实例 2：编排单元 `OTask` -/

inductive OTaskCmd where
  | claim (a : AgentId)
  | complete (a : AgentId) (epoch token : Nat) (ok : Bool)
  | expire
  deriving Repr

/-- 单任务状态机：`Cap = Unit`，`commit = id`；编排的凭证由 `OTask` 自身携带。 -/
noncomputable def taskStep (t : OTask) (_ : Unit) (c : OTaskCmd) : Option (OTask × Unit) :=
  match c with
  | .claim a =>
      if h : t.canClaim a then some (t.claim a h, ()) else none
  | .complete a epoch token ok =>
      match t.complete a epoch token ok with
      | some t' => some (t', ())
      | none => none
  | .expire =>
      if t.state = .claimed then some (t.expire, ()) else none

def taskGuard (t : OTask) (_ : Unit) (c : OTaskCmd) : Prop :=
  match c with
  | .claim a => t.canClaim a
  | .complete a epoch token ok => t.complete a epoch token ok ≠ none
  | .expire => t.state = .claimed

theorem taskStep_guard : ∀ (t : OTask) (κ : Unit) (c : OTaskCmd) (t' : OTask) (κ' : Unit),
    taskStep t κ c = some (t', κ') → taskGuard t κ c := by
  intro t κ c t' κ' h
  cases c with
  | claim a =>
      by_cases hc : t.canClaim a
      · simpa [taskGuard] using hc
      · simp [taskStep, hc] at h
  | complete a epoch token ok =>
      by_cases hc : t.complete a epoch token ok = none
      · simp [taskStep, hc] at h
      · simpa [taskGuard] using hc
  | expire =>
      by_cases hs : t.state = .claimed
      · simpa [taskGuard] using hs
      · have hnone : taskStep t κ .expire = none := by
          simp [taskStep, hs]
        simp [hnone] at h

/-- 单任务策略：ready 就 claim；claimed 就完成；其它状态没有可执行命令。 -/
noncomputable def taskPolicy (t : OTask) : OTaskCmd :=
  if t.canClaim 0 then .claim 0
  else if t.state = .claimed then
    .complete (t.assignee.getD 0) t.epoch t.token true
  else .expire

/-- 编排单元也满足统一 System 契约；`view` 暴露状态以便 policy 做决策。 -/
noncomputable def taskSystem : System OTask OTask OTaskCmd Unit where
  view t := t
  policy := taskPolicy
  current _ := some ()
  guard := taskGuard
  step := taskStep
  commit s _ := s
  halt t _ := t.state.isTerminal
  step_guard := taskStep_guard

theorem task_claim_step (t : OTask) (a : AgentId) (h : t.canClaim a) :
    taskStep t () (.claim a) = some (t.claim a h, ()) := by
  simp [taskStep, h]

theorem task_stale_complete_none (t : OTask) (a : AgentId) (epoch token : Nat) (ok : Bool)
    (h : t.complete a epoch token ok = none) :
    taskStep t () (.complete a epoch token ok) = none := by
  simp [taskStep, h]

theorem task_expire_step (t : OTask) (hstate : t.state = .claimed) :
    taskStep t () .expire = some (t.expire, ()) := by
  simp [taskStep, hstate]

theorem task_expire_not_claimed (t : OTask) (hstate : t.state ≠ .claimed) :
    taskStep t () .expire = none := by
  simp [taskStep, hstate]


/-! ## 实例 3：多任务 board -/

inductive BoardEvent where
  | claimed (id : Nat) (a : AgentId)
  | completed (id : Nat) (a : AgentId) (ok : Bool)
  | expired (id : Nat)
  deriving Repr

/-- 一个可寻址的任务板：`task id` 返回该任务；`ids` 用于 halt 扫描。 -/
structure Board where
  ids : List Nat := []
  task : Nat → Option OTask := fun _ => none
  events : List BoardEvent := []

inductive BoardCmd where
  | claim (id : Nat) (a : AgentId)
  | complete (id : Nat) (a : AgentId) (epoch token : Nat) (ok : Bool)
  | expire (id : Nat)
  deriving Repr

def BoardEvent.ofCmd : BoardCmd → BoardEvent
  | .claim id a => .claimed id a
  | .complete id a _ _ ok => .completed id a ok
  | .expire id => .expired id

def Board.set (b : Board) (id : Nat) (t : OTask) : Board :=
  { b with task := fun i => if i = id then some t else b.task i }

theorem Board.set_same (b : Board) (id : Nat) (t : OTask) :
    (b.set id t).task id = some t := by
  simp [Board.set]

theorem Board.set_other (b : Board) (id other : Nat) (t : OTask) (h : other ≠ id) :
    (b.set id t).task other = b.task other := by
  simp [Board.set, h]

/-- 板上没有 ready 任务：进展性的反面条件，不是 halt 条件。 -/
def Board.noReady (b : Board) : Bool :=
  b.ids.all (fun id =>
    match b.task id with
    | none => true
    | some t => t.state != .ready)

/-- 板上所有任务都进入终态：真正的 halt 条件。 -/
def Board.allTerminal (b : Board) : Bool :=
  b.ids.all (fun id =>
    match b.task id with
    | none => true
    | some t => t.state.isTerminal)

/-- 板上某个任务可被 `a` claim。 -/
def Board.readyTask (b : Board) (id : Nat) (a : AgentId) : Prop :=
  ∃ t, b.task id = some t ∧ t.canClaim a

def boardGuard (b : Board) (_ : Unit) (c : BoardCmd) : Prop :=
  match c with
  | .claim id a => b.readyTask id a
  | .complete id a epoch token ok =>
      ∃ t, b.task id = some t ∧ t.complete a epoch token ok ≠ none
  | .expire id => ∃ t, b.task id = some t ∧ t.state = .claimed

noncomputable def boardStep (b : Board) (_ : Unit) (c : BoardCmd) : Option (Board × Unit) :=
  match c with
  | .claim id a =>
      match b.task id with
      | some t =>
          if h : t.canClaim a then some (b.set id (t.claim a h), ()) else none
      | none => none
  | .complete id a epoch token ok =>
      match b.task id with
      | some t =>
          match t.complete a epoch token ok with
          | some t' => some (b.set id t', ())
          | none => none
      | none => none
  | .expire id =>
      match b.task id with
      | some t => if t.state = .claimed then some (b.set id t.expire, ()) else none
      | none => none

def boardCommit (b : Board) (c : BoardCmd) : Board :=
  { b with events := b.events ++ [BoardEvent.ofCmd c] }

def boardHalt (b : Board) (_ : BoardCmd) : Bool := b.allTerminal

/-- 选第一个可 claim 的 ready 任务；否则选第一个 claimed 任务完成它。 -/
noncomputable def boardPolicy (b : Board) : BoardCmd :=
  match b.ids.find? (fun id =>
      match b.task id with
      | some t => decide (t.canClaim 0)
      | none => false) with
  | some id => .claim id 0
  | none =>
      match b.ids.find? (fun id =>
          match b.task id with
          | some t => decide (t.state = .claimed)
          | none => false) with
      | some id =>
          match b.task id with
          | some t => .complete id (t.assignee.getD 0) t.epoch t.token true
          | none => .expire 0
      | none => .expire 0

theorem boardStep_guard : ∀ (b : Board) (κ : Unit) (c : BoardCmd) (b' : Board) (κ' : Unit),
    boardStep b κ c = some (b', κ') → boardGuard b κ c := by
  intro b κ c b' κ' h
  cases c with
  | claim id a =>
      cases ht : b.task id with
      | none => simp [boardStep, ht] at h
      | some t =>
          by_cases hc : t.canClaim a
          · exact ⟨t, ht, hc⟩
          · simp [boardStep, ht, hc] at h
  | complete id a epoch token ok =>
      cases ht : b.task id with
      | none => simp [boardStep, ht] at h
      | some t =>
          by_cases hc : t.complete a epoch token ok = none
          · simp [boardStep, ht, hc] at h
          · exact ⟨t, ht, hc⟩
  | expire id =>
      cases ht : b.task id with
      | none => simp [boardStep, ht] at h
      | some t =>
          by_cases hs : t.state = .claimed
          · exact ⟨t, ht, hs⟩
          · have hnone : boardStep b κ (.expire id) = none := by
              simp [boardStep, ht, hs]
            simp [hnone] at h

/-- 多任务 board 接入统一 System：`Cap = Unit`，事件由 `commit` 追加。 -/
noncomputable def boardSystem : System Board Board BoardCmd Unit where
  view b := b
  policy := boardPolicy
  current _ := some ()
  guard := boardGuard
  step := boardStep
  commit := boardCommit
  halt := boardHalt
  step_guard := boardStep_guard

theorem board_claim_step (b : Board) (id : Nat) (a : AgentId) (t : OTask)
    (ht : b.task id = some t) (h : t.canClaim a) :
    boardStep b () (.claim id a) = some (b.set id (t.claim a h), ()) := by
  simp [boardStep, ht, h]

theorem board_claim_missing (b : Board) (id : Nat) (a : AgentId)
    (h : b.task id = none) : boardStep b () (.claim id a) = none := by
  simp [boardStep, h]

theorem board_claim_guard_rejected (b : Board) (id : Nat) (a : AgentId) (t : OTask)
    (ht : b.task id = some t) (h : ¬ t.canClaim a) :
    boardStep b () (.claim id a) = none := by
  simp [boardStep, ht, h]

theorem board_complete_stale (b : Board) (id : Nat) (a : AgentId) (epoch token : Nat)
    (ok : Bool) (t : OTask) (ht : b.task id = some t)
    (h : t.complete a epoch token ok = none) :
    boardStep b () (.complete id a epoch token ok) = none := by
  simp [boardStep, ht, h]

theorem board_expire_step (b : Board) (id : Nat) (t : OTask)
    (ht : b.task id = some t) (hstate : t.state = .claimed) :
    boardStep b () (.expire id) = some (b.set id t.expire, ()) := by
  simp [boardStep, ht, hstate]

theorem board_expire_not_claimed (b : Board) (id : Nat) (t : OTask)
    (ht : b.task id = some t) (hstate : t.state ≠ .claimed) :
    boardStep b () (.expire id) = none := by
  simp [boardStep, ht, hstate]

/-- claim 一个任务不会改变另一个任务。 -/
theorem board_claim_preserves_other (b : Board) (id other : Nat) (a : AgentId)
    (t : OTask) (ht : b.task id = some t) (h : t.canClaim a) (hne : other ≠ id) :
    (boardStep b () (.claim id a)).map (fun p => p.1.task other) = some (b.task other) := by
  rw [board_claim_step b id a t ht h]
  simp [Board.set_other b id other (t.claim a h) hne]

/-- claim 会作为事件被 commit 追加，而不是隐藏改写。 -/
theorem board_commit_appends (b : Board) (c : BoardCmd) :
    (boardCommit b c).events = b.events ++ [BoardEvent.ofCmd c] := by
  simp [boardCommit]

/-- halt 等价于板上所有任务都进入终态。 -/
theorem board_halt_iff (b : Board) (c : BoardCmd) :
    boardHalt b c = true ↔ b.allTerminal = true := by
  rfl

/-- board 级一步 halt 后，统一回路不再继续。 -/
theorem board_run_halted (b b' : Board) (c : BoardCmd) (n : Nat)
    (htick : boardSystem.tick b = some (b', c))
    (hhalt : boardSystem.halt b' c = true) :
    boardSystem.run (n + 1) b = b' :=
  run_halted boardSystem n b b' c htick hhalt


/-! ## Board 的进展性 -/

/-- 从 `noReady = false` 推出板上存在一个 ready 任务。 -/
theorem board_noReady_has_ready (b : Board) (h : b.noReady = false) :
    ∃ id, id ∈ b.ids ∧ ∃ t, b.task id = some t ∧ t.state = .ready := by
  unfold Board.noReady at h
  obtain ⟨id, hid, hnot⟩ := List.all_eq_false.mp h
  cases ht : b.task id with
  | none =>
      have hfalse : False := by
        simp [ht] at hnot
      exact hfalse.elim
  | some t =>
      have hnot' : ¬ ((t.state != .ready) = true) := by
        simpa [ht] using hnot
      have hstate : t.state = .ready := by
        by_cases hs : t.state = .ready
        · exact hs
        · have hbne : (t.state != .ready) = true := bne_iff_ne.mpr hs
          exact (hnot' hbne).elim
      exact ⟨id, hid, t, ht, hstate⟩

/-- 存在可 claim 的任务：某个 task 拥有一个合格的 agent。 -/
def Board.claimable (b : Board) : Prop :=
  ∃ id, id ∈ b.ids ∧ ∃ t, b.task id = some t ∧ ∃ a, t.canClaim a

/-- 进展性：若 `noReady = false`，且每个 ready 任务都有一个可 claim 的 agent，
    则存在可 claim 的任务。 -/
theorem board_progress (b : Board) (h : b.noReady = false)
    (hclaim : ∀ id t, id ∈ b.ids → b.task id = some t →
      t.state = .ready → ∃ a, t.canClaim a) :
    b.claimable := by
  obtain ⟨id, hid, t, ht, hstate⟩ := board_noReady_has_ready b h
  obtain ⟨a, hc⟩ := hclaim id t hid ht hstate
  exact ⟨id, hid, t, ht, a, hc⟩

/-- 进展性（单步）：若 `noReady = false` 且 ready 任务都可 claim，
    则存在一条 enabled 的 claim step。 -/
theorem board_progress_step (b : Board) (h : b.noReady = false)
    (hclaim : ∀ id t, id ∈ b.ids → b.task id = some t →
      t.state = .ready → ∃ a, t.canClaim a) :
    ∃ c : BoardCmd, boardStep b () c ≠ none := by
  obtain ⟨id, hid, t, ht, a, hc⟩ := board_progress b h hclaim
  exact ⟨.claim id a, by
    rw [board_claim_step b id a t ht hc]
    simp⟩

/-- 可 claim 的任务确实能产生一个 claim step。 -/
theorem board_claimable_step (b : Board) (id : Nat) (a : AgentId) (t : OTask)
    (ht : b.task id = some t) (hc : t.canClaim a) :
    ∃ b' : Board, boardStep b () (.claim id a) = some (b', ()) :=
  ⟨b.set id (t.claim a hc), board_claim_step b id a t ht hc⟩


/-! ## Board 的最终终止与公平性 -/

/-- 完成一个 ready 任务：claim 后直接标记 completed（对应 claim+complete 两步的结果）。 -/
noncomputable def Board.finish (b : Board) (id : Nat) (a : AgentId) : Board :=
  match b.task id with
  | some t =>
      if h : t.canClaim a then
        b.set id { (t.claim a h) with state := .completed }
      else b
  | none => b

theorem claim_then_complete (t : OTask) (a : AgentId) (h : t.canClaim a) :
    (t.claim a h).complete a (t.claim a h).epoch (t.claim a h).token true =
      some { (t.claim a h) with state := .completed } := by
  simp [Harness.Orchestration.Task.complete, Harness.Orchestration.Task.claim]

theorem Board.finish_eq_set (b : Board) (id : Nat) (a : AgentId) (t : OTask)
    (ht : b.task id = some t) (h : t.canClaim a) :
    b.finish id a = b.set id { (t.claim a h) with state := .completed } := by
  simp [Board.finish, ht, h]

theorem Board.finish_same (b : Board) (id : Nat) (a : AgentId) (t : OTask)
    (ht : b.task id = some t) (h : t.canClaim a) :
    (b.finish id a).task id = some { (t.claim a h) with state := .completed } := by
  simp [Board.finish, ht, h, Board.set_same]

theorem Board.set_set (b : Board) (id : Nat) (t1 t2 : OTask) :
    (b.set id t1).set id t2 = b.set id t2 := by
  unfold Board.set
  congr 1
  funext i
  by_cases h : i = id <;> simp [h]

/-- `finish` 等价于合法的 claim + complete 两步。 -/
theorem board_finish_eq_claim_complete (b : Board) (id : Nat) (a : AgentId) (t : OTask)
    (ht : b.task id = some t) (h : t.canClaim a) :
    b.finish id a = b.set id { (t.claim a h) with state := .completed } ∧
    (∃ b1,
      boardStep b () (.claim id a) = some (b1, ()) ∧
      boardStep b1 () (.complete id a (t.claim a h).epoch (t.claim a h).token true) =
        some (b.finish id a, ())) := by
  refine ⟨Board.finish_eq_set b id a t ht h, ?_⟩
  refine ⟨b.set id (t.claim a h), board_claim_step b id a t ht h, ?_⟩
  rw [Board.finish_eq_set b id a t ht h]
  simp [boardStep, Board.set_same, claim_then_complete, Board.set_set]

theorem Board.finish_other (b : Board) (id other : Nat) (a : AgentId)
    (hne : other ≠ id) : (b.finish id a).task other = b.task other := by
  unfold Board.finish
  cases ht : b.task id with
  | none => simp
  | some t =>
      by_cases hc : t.canClaim a
      · have hset := Board.set_other b id other { (t.claim a hc) with state := .completed } hne
        simpa [hc] using hset
      · simp [hc]

theorem Board.finish_ids (b : Board) (id : Nat) (a : AgentId) :
    (b.finish id a).ids = b.ids := by
  unfold Board.finish
  cases ht : b.task id with
  | none => rfl
  | some t =>
      by_cases hc : t.canClaim a <;> simp [hc, Board.set]

/-- 按给定顺序依次完成 `ids` 中的任务。 -/
noncomputable def Board.schedule (b : Board) (a : AgentId) : List Nat → Board
  | [] => b
  | id :: rest => (b.finish id a).schedule a rest

/-- 调度不碰不在列表中的任务。 -/
theorem Board.schedule_preserves (b : Board) (a : AgentId) (ids : List Nat)
    (id : Nat) (h : id ∉ ids) :
    (b.schedule a ids).task id = b.task id := by
  induction ids generalizing b with
  | nil => rfl
  | cons x xs ih =>
      have hx : id ≠ x := by
        intro hh
        exact h (by simp [hh])
      have hnotin : id ∉ xs := by
        intro hh
        exact h (by simp [hh])
      change ((b.finish x a).schedule a xs).task id = b.task id
      rw [ih (b := b.finish x a) hnotin]
      exact Board.finish_other b x id a hx

theorem Board.schedule_ids (b : Board) (a : AgentId) (ids : List Nat) :
    (b.schedule a ids).ids = b.ids := by
  induction ids generalizing b with
  | nil => rfl
  | cons x xs ih =>
      simp [Board.schedule, Board.finish_ids, ih]

/-- 只要初始任务可 claim，按顺序调度后每个任务都 completed。 -/
theorem Board.schedule_completes (b : Board) (a : AgentId) (ids : List Nat)
    (hnd : ids.Nodup)
    (hready : ∀ id ∈ ids, ∃ t, b.task id = some t ∧ t.canClaim a) :
    ∀ id ∈ ids, ∃ t, (b.schedule a ids).task id = some t ∧ t.state = .completed := by
  induction ids generalizing b with
  | nil => intro id hid; simp at hid
  | cons x xs ih =>
      intro id hid
      rw [List.mem_cons] at hid
      rcases hid with hEq | hid
      · rw [hEq]
        obtain ⟨t, ht, hc⟩ := hready x (by simp)
        have hfinish : (b.finish x a).task x =
            some { (t.claim a hc) with state := .completed } :=
          Board.finish_same b x a t ht hc
        have hnotin : x ∉ xs := (List.nodup_cons.mp hnd).1
        have hpres := Board.schedule_preserves (b.finish x a) a xs x hnotin
        refine ⟨{ (t.claim a hc) with state := .completed }, ?_, rfl⟩
        change ((b.finish x a).schedule a xs).task x =
          some { (t.claim a hc) with state := .completed }
        rw [hpres, hfinish]
      · have hnd' : xs.Nodup := (List.nodup_cons.mp hnd).2
        have hready' : ∀ y ∈ xs, ∃ t, (b.finish x a).task y = some t ∧ t.canClaim a := by
          intro y hy
          obtain ⟨t, ht, hc⟩ := hready y (by simp [hy])
          have hyx : y ≠ x := by
            intro hyx
            subst hyx
            exact (List.nodup_cons.mp hnd).1 hy
          refine ⟨t, ?_, hc⟩
          rw [Board.finish_other b x y a hyx]
          exact ht
        exact ih (b := b.finish x a) hnd' hready' id hid

/-- board 上的所有任务都 completed。 -/
def Board.allCompleted (b : Board) : Bool :=
  b.ids.all (fun id =>
    match b.task id with
    | some t => t.state == .completed
    | none => false)

/-- 公平性：调度完成后，`ids` 中的每个任务都 completed。 -/
theorem Board.schedule_fair (b : Board) (a : AgentId)
    (hnd : b.ids.Nodup)
    (hready : ∀ id ∈ b.ids, ∃ t, b.task id = some t ∧ t.canClaim a) :
    ∀ id ∈ b.ids, ∃ t, (b.schedule a b.ids).task id = some t ∧ t.state = .completed :=
  Board.schedule_completes b a b.ids hnd hready

/-- 最终终止：按公平顺序调度后，board 上所有任务 completed。 -/
theorem Board.schedule_all_completed (b : Board) (a : AgentId)
    (hnd : b.ids.Nodup)
    (hready : ∀ id ∈ b.ids, ∃ t, b.task id = some t ∧ t.canClaim a) :
    (b.schedule a b.ids).allCompleted = true := by
  unfold Board.allCompleted
  rw [Board.schedule_ids]
  rw [List.all_eq_true]
  intro id hid
  obtain ⟨t, ht, hstate⟩ := Board.schedule_fair b a hnd hready id hid
  simp [ht, hstate]

/-- 最终终止的等价表述：存在一个调度结果，`ids` 中所有任务 completed。 -/
theorem board_terminates (b : Board) (a : AgentId)
    (hnd : b.ids.Nodup)
    (hready : ∀ id ∈ b.ids, ∃ t, b.task id = some t ∧ t.canClaim a) :
    ∃ b', (∀ id ∈ b.ids, ∃ t, b'.task id = some t ∧ t.state = .completed) ∧
      b' = b.schedule a b.ids :=
  ⟨b.schedule a b.ids, Board.schedule_fair b a hnd hready, rfl⟩


/-! ## 公平调度系统：`System.run` 终止 -/

/-- 公平调度的状态：board + 待处理 id 列表（按顺序）。 -/
structure FairState where
  board : Board
  pending : List Nat

def fairInit (b : Board) : FairState := { board := b, pending := b.ids }

/-- 只处理队首 id：claim 它；`finish` 负责 claim + complete 的结果。 -/
noncomputable def fairPolicy (s : FairState) : BoardCmd :=
  match s.pending with
  | [] => .expire 0
  | id :: _ => .claim id 0

def fairGuard (s : FairState) (_ : Unit) (c : BoardCmd) : Prop :=
  match s.pending, c with
  | id :: _, .claim id' 0 =>
      id' = id ∧ ∃ t, s.board.task id = some t ∧ t.canClaim 0
  | _, _ => False

noncomputable def fairStep (s : FairState) (_ : Unit) (c : BoardCmd) : Option (FairState × Unit) :=
  if _h : fairGuard s () c then
    match s.pending with
    | [] => none
    | id :: rest => some ({ board := s.board.finish id 0, pending := rest }, ())
  else none

noncomputable def fairSystem : System FairState FairState BoardCmd Unit where
  view := id
  policy := fairPolicy
  current _ := some ()
  guard := fairGuard
  step := fairStep
  commit s _ := s
  halt s _ := s.pending.isEmpty
  step_guard := by
    intro s κ c s' κ' h
    by_cases hg : fairGuard s () c
    · exact hg
    · simp [fairStep, hg] at h

/-- 公平系统的一次 tick：完成队首任务，pending 前进一格。 -/
theorem fair_tick (s : FairState) (id : Nat) (rest : List Nat) (t : OTask)
    (hp : s.pending = id :: rest) (ht : s.board.task id = some t) (hc : t.canClaim 0) :
    fairSystem.tick s =
      some ({ board := s.board.finish id 0, pending := rest }, .claim id 0) := by
  have hg : fairGuard s () (.claim id 0) := by
    simp [fairGuard, hp, ht, hc]
  simp [System.tick, fairSystem, fairPolicy, fairStep, hp, hg]

/-- 辅助：从显式 board/pending 出发，fairSystem 的 fuel 运行等于顺序 schedule。 -/
theorem fair_run_schedule_aux (b : Board) (pending : List Nat)
    (hnd : pending.Nodup)
    (hready : ∀ id ∈ pending, ∃ t, b.task id = some t ∧ t.canClaim 0) :
    (fairSystem.run pending.length { board := b, pending := pending }).board =
      b.schedule 0 pending ∧
    (fairSystem.run pending.length { board := b, pending := pending }).pending = [] := by
  induction pending generalizing b with
  | nil => simp [fairSystem, Board.schedule]
  | cons id rest ih =>
      obtain ⟨t, ht, hc⟩ := hready id (by simp)
      have hnd' : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hnotin : id ∉ rest := (List.nodup_cons.mp hnd).1
      have htick := fair_tick { board := b, pending := id :: rest } id rest t rfl ht hc
      by_cases hrest : rest = []
      · subst hrest
        simp only [List.length_cons, List.length_nil]
        rw [System.run_succ, htick]
        simp [fairSystem, Board.schedule]
      · have hhalt : (fairSystem.halt
            { board := b.finish id 0, pending := rest } (.claim id 0)) = false := by
          simp [fairSystem, hrest]
        have hready' : ∀ y ∈ rest,
            ∃ t, (b.finish id 0).task y = some t ∧ t.canClaim 0 := by
          intro y hy
          obtain ⟨t', ht', hc'⟩ := hready y (by simp [hy])
          have hyid : y ≠ id := by
            intro h; subst h; exact hnotin hy
          refine ⟨t', ?_, hc'⟩
          rw [Board.finish_other b id y 0 hyid]
          exact ht'
        have ih' := ih (b := b.finish id 0) hnd' hready'
        simp only [List.length_cons]
        rw [System.run_succ, htick]
        dsimp only
        rw [hhalt]
        simp only [Board.schedule]
        change (fairSystem.run rest.length { board := b.finish id 0, pending := rest }).board =
            (b.finish id 0).schedule 0 rest ∧
          (fairSystem.run rest.length { board := b.finish id 0, pending := rest }).pending = []
        exact ih'

/-- 公平系统的 fuel 运行等价于 `Board.schedule`：pending 全部处理，board 被逐个 finish。 -/
theorem fair_run_schedule (s : FairState) (hnd : s.pending.Nodup)
    (hready : ∀ id ∈ s.pending, ∃ t, s.board.task id = some t ∧ t.canClaim 0) :
    (fairSystem.run s.pending.length s).board = s.board.schedule 0 s.pending ∧
    (fairSystem.run s.pending.length s).pending = [] := by
  cases s with
  | mk b pending => simpa using fair_run_schedule_aux b pending hnd hready

/-- 公平调度的终止与公平性：从 `fairInit b` 出发，`System.run b.ids.length` 全完成。 -/
theorem fair_run_terminates (b : Board)
    (hnd : b.ids.Nodup)
    (hready : ∀ id ∈ b.ids, ∃ t, b.task id = some t ∧ t.canClaim 0) :
    ∃ s', fairSystem.run b.ids.length (fairInit b) = s' ∧
      s'.pending = [] ∧
      (∀ id ∈ b.ids, ∃ t, s'.board.task id = some t ∧ t.state = .completed) := by
  have hrun := fair_run_schedule (fairInit b) hnd (by simpa [fairInit] using hready)
  refine ⟨fairSystem.run b.ids.length (fairInit b), rfl, hrun.2, ?_⟩
  have hboard : (fairSystem.run b.ids.length (fairInit b)).board =
      b.schedule 0 b.ids := by
    simpa [fairInit] using hrun.1
  rw [hboard]
  exact Board.schedule_fair b 0 hnd hready

end Harness.Unified
