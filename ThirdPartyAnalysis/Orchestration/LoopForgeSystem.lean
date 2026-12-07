import Harness.WorkflowSystem
import Harness.Progress
import ThirdPartyAnalysis.Orchestration.LoopForge

/-!
# LoopForge 的统一 `System` 实例

`LoopForge.lean` 证明了 LOOP 的局部守卫：路由、汇合、返工重置、attempt 围栏、
runner 租约。本文件把这些守卫装配成 `Harness.Unified.System`：

- `S = LoopRunState`：冻结的 workflow、节点状态、attempt、generation、route、
  rework、workspace、当前 runner 租约与事件；
- `Cmd`：start / complete / skip / awaitGate / approve / reject / retry / cancel /
  bumpGeneration / claimRunner / startRunner / completeRunner / expireRunner / nop；
- `Cap = Unit`：线性凭证放在命令里（generation + attempt），与 `taskSystem` 同构；
- `guard`：依赖/汇合就绪、generation/attempt 匹配、返工预算、gate 状态、runner owner；
- `commit`：追加事件；
- `halt`：所有节点进入终态。

`awaitGate` 是 human gate 的入口：就绪的 pending 节点进入 `waitingApproval`，
从而让外部 `resume` 的 approve/reject 可达。`complete` 的守卫直接调用
`shouldCommit`，因此晚到的成功结果可以提交，而失败结果必须匹配当前 attempt。
`bumpGeneration` 推进 run generation。runner 租约命令直接作用在
`LoopRunState.runner` 上，而不是一个脱离 run 状态的独立模型。

再用 `Harness.WorkflowSystem` 包装：

- `definition` 是冻结的 `Workflow`；
- `waiting` 是存在 `waiting_approval` 节点；
- `resume` 只接受 gate 的 approve/reject。

这样 LoopForge 不只是“可以手动编码成 System”，而是直接给出一个可检查的实例，
并复用统一层的 `step_guard`、`runWith_definition`。
-/

namespace LoopForgeOrchestration

open Classical
open Harness.Unified
open Harness.WorkflowSystem

/-! ## 1. Run 状态与派生守卫 -/

structure LoopRunState where
  wf : Workflow
  status : Nat → StepStatus := fun _ => .pending
  attempt : Nat → Nat := fun _ => 0
  generation : Nat := 0
  route : Nat → List Nat := fun _ => []
  rework : Nat → Nat := fun _ => 0
  maxReworks : Nat → Nat := fun _ => 3
  workspace : Nat → Nat := fun _ => 0
  /-- 当前 run 的 runner 任务租约；`none` 表示没有租约。 -/
  runner : Option RunnerTask := none
  events : List Nat := []

def LoopRunState.nodeOf (s : LoopRunState) (n : Nat) : Option Node :=
  s.wf.nodes.find? (fun x => x.id == n)

def LoopRunState.joinRuleOf (s : LoopRunState) (n : Nat) : JoinRule :=
  match s.nodeOf n with
  | some x => x.joinRule
  | none => .allSuccess

def LoopRunState.sourceDefault (s : LoopRunState) (e : Edge) : Option Nat :=
  match s.nodeOf e.source with
  | some x => x.defaultTarget
  | none => none

def LoopRunState.sourceAnyMatch (s : LoopRunState) (e : Edge) : Bool :=
  (Routing.Outgoing s.wf e.source).any (fun x => x.matches (s.route e.source))

def LoopRunState.outcome (s : LoopRunState) (e : Edge) : EdgeOutcome :=
  edgeOutcome s.status (s.sourceDefault e) (s.sourceAnyMatch e) e (s.route e.source)

def LoopRunState.incoming (s : LoopRunState) (n : Nat) : List EdgeOutcome :=
  (s.wf.edges.filter (fun e => e.target == n)).map (s.outcome)

def LoopRunState.readiness (s : LoopRunState) (n : Nat) : Readiness :=
  classify (s.incoming n) (s.joinRuleOf n)

def LoopRunState.reworkBudget (s : LoopRunState) (n : Nat) : ReworkBudget :=
  { count := s.rework n, max := s.maxReworks n }

def LoopRunState.reworkAllows (s : LoopRunState) (n : Nat) : Prop :=
  (s.reworkBudget n).allows = true

/-! ## 2. 命令、guard 与状态更新 -/

inductive LoopRunCmd where
  | start (n attempt : Nat)
  | complete (n generation attempt : Nat) (ok : Bool)
  | skip (n : Nat)
  /-- human gate 入口：把就绪的 pending 节点置为 waiting_approval。 -/
  | awaitGate (n : Nat)
  | approve (n : Nat)
  | reject (n target : Nat)
  | retry (n attempt : Nat)
  | cancel (n : Nat)
  /-- 推进 run generation，fence 旧 generation 的结果。 -/
  | bumpGeneration
  | claimRunner (r now ttl : Nat)
  | startRunner (r : Nat)
  | completeRunner (r : Nat) (st : RunnerTaskStatus)
  | expireRunner
  | nop
  deriving Repr

/-- `complete` 的守卫完全交给 `shouldCommit`：generation 必须匹配、节点仍在执行，
    成功结果可以晚于 attempt 递增，失败结果必须匹配当前 attempt。
    `awaitGate` 要求节点存在、pending 且汇合就绪。
    `reject` 要求 target 是 rejector 的祖先（受控返工，不是任意跳转）。 -/
def LoopRunState.guard (s : LoopRunState) (_ : Unit) (c : LoopRunCmd) : Prop :=
  match c with
  | .start n a =>
      s.nodeOf n ≠ none ∧ s.status n = .pending ∧
        s.readiness n = .ready ∧ a = s.attempt n + 1
  | .complete n g a ok =>
      s.nodeOf n ≠ none ∧
        shouldCommit s.generation (s.status n) (s.attempt n) ⟨g, a, ok⟩ = true
  | .skip n =>
      s.nodeOf n ≠ none ∧ s.status n = .pending ∧ s.readiness n = .skip
  | .awaitGate n =>
      s.nodeOf n ≠ none ∧ s.status n = .pending ∧ s.readiness n = .ready
  | .approve n => s.nodeOf n ≠ none ∧ s.status n = .waitingApproval
  | .reject n target =>
      s.nodeOf n ≠ none ∧ s.nodeOf target ≠ none ∧
        s.status n = .waitingApproval ∧ target ≠ n ∧
        Reaches s.wf target n ∧ ¬ Reaches s.wf n target ∧
        s.reworkAllows target
  | .retry n a =>
      s.nodeOf n ≠ none ∧
        (s.status n = .failed ∨ s.status n = .waitingApproval ∨
          s.status n = .cancelled ∨ s.status n = .succeeded) ∧
        a = s.attempt n + 1
  | .cancel n =>
      s.nodeOf n ≠ none ∧
        (s.status n = .running ∨ s.status n = .waitingApproval ∨ s.status n = .pending)
  | .bumpGeneration => True
  | .claimRunner r now ttl =>
      Option.bind s.runner (fun t => t.claim r now ttl) ≠ none
  | .startRunner r =>
      Option.bind s.runner (fun t => t.start r) ≠ none
  | .completeRunner r st =>
      Option.bind s.runner (fun t => t.complete r st) ≠ none
  | .expireRunner => s.runner ≠ none
  | .nop => False

def LoopRunState.setStatus (s : LoopRunState) (n : Nat) (st : StepStatus) :
    Nat → StepStatus :=
  fun x => if x = n then st else s.status x

def LoopRunState.setAttempt (s : LoopRunState) (n a : Nat) : Nat → Nat :=
  fun x => if x = n then a else s.attempt x

def LoopRunState.setWorkspace (s : LoopRunState) (n v : Nat) : Nat → Nat :=
  fun x => if x = n then v else s.workspace x

noncomputable def LoopRunState.applyReject (s : LoopRunState) (n target : Nat) :
    LoopRunState :=
  let reset : Nat → Prop := fun x => ResetSet s.wf target n x
  { s with
      status := fun x => if reset x then .pending else s.status x
      route := fun x => if reset x then [] else s.route x
      rework := fun x => if x = target then s.rework x + 1 else s.rework x }

noncomputable def LoopRunState.applyRetry (s : LoopRunState) (n a : Nat) :
    LoopRunState :=
  let reset : Nat → Prop := fun x => RetryReset s.wf n s.status x
  { s with
      status := fun x => if reset x then .pending else s.status x
      attempt := s.setAttempt n a
      route := fun x => if reset x then [] else s.route x }

noncomputable def LoopRunState.apply (s : LoopRunState) (c : LoopRunCmd) :
    LoopRunState :=
  match c with
  | .start n a =>
      { s with status := s.setStatus n .running, attempt := s.setAttempt n a }
  | .complete n _ _ ok =>
      { s with
          status := s.setStatus n (if ok then .succeeded else .failed)
          workspace := if ok then s.setWorkspace n (s.workspace n + 1) else s.workspace }
  | .skip n => { s with status := s.setStatus n .skipped }
  | .awaitGate n => { s with status := s.setStatus n .waitingApproval }
  | .approve n => { s with status := s.setStatus n .succeeded }
  | .reject n target => s.applyReject n target
  | .retry n a => s.applyRetry n a
  | .cancel n => { s with status := s.setStatus n .cancelled }
  | .bumpGeneration => { s with generation := s.generation + 1 }
  | .claimRunner r now ttl =>
      { s with runner := Option.bind s.runner (fun t => t.claim r now ttl) }
  | .startRunner r =>
      { s with runner := Option.bind s.runner (fun t => t.start r) }
  | .completeRunner r st =>
      { s with runner := Option.bind s.runner (fun t => t.complete r st) }
  | .expireRunner => { s with runner := s.runner.map RunnerTask.expire }
  | .nop => s

noncomputable def step (s : LoopRunState) (_ : Unit) (c : LoopRunCmd) :
    Option (LoopRunState × Unit) :=
  if _h : s.guard () c then some (s.apply c, ()) else none

theorem step_guard (s : LoopRunState) (κ : Unit) (c : LoopRunCmd)
    (s' : LoopRunState) (κ' : Unit) (h : step s κ c = some (s', κ')) :
    s.guard κ c := by
  unfold step at h
  split at h
  · rename_i hg
    exact hg
  · simp at h

theorem step_none_of_not_guard (s : LoopRunState) (c : LoopRunCmd)
    (h : ¬ s.guard () c) : step s () c = none := by
  unfold step
  split
  · rename_i hg
    exact absurd hg h
  · rfl

def cmdCode : LoopRunCmd → Nat
  | .start _ _ => 1
  | .complete _ _ _ _ => 2
  | .skip _ => 3
  | .awaitGate _ => 4
  | .approve _ => 5
  | .reject _ _ => 6
  | .retry _ _ => 7
  | .cancel _ => 8
  | .bumpGeneration => 9
  | .claimRunner _ _ _ => 10
  | .startRunner _ => 11
  | .completeRunner _ _ => 12
  | .expireRunner => 13
  | .nop => 0

def commit (s : LoopRunState) (c : LoopRunCmd) : LoopRunState :=
  { s with events := s.events ++ [cmdCode c] }

/-! ## 3. 调度与终止 -/

/-- 第一个需要等待人工批准的 pending 节点。 -/
def LoopRunState.firstAwait (s : LoopRunState) : Option Node :=
  List.find? (α := Node)
    (fun x => (s.status x.id == .pending) && (s.readiness x.id == .ready) &&
      x.humanGate) s.wf.nodes

/-- 第一个 pending 且汇合就绪的节点。 -/
def LoopRunState.firstPendingReady (s : LoopRunState) : Option Node :=
  List.find? (α := Node)
    (fun x => (s.status x.id == .pending) && (s.readiness x.id == .ready)) s.wf.nodes

/-- 第一个应被跳过的 pending 节点。 -/
def LoopRunState.firstPendingSkip (s : LoopRunState) : Option Node :=
  List.find? (α := Node)
    (fun x => (s.status x.id == .pending) && (s.readiness x.id == .skip)) s.wf.nodes

/-- 第一个正在执行的节点。 -/
def LoopRunState.firstInFlight (s : LoopRunState) : Option Node :=
  List.find? (α := Node) (fun x => (s.status x.id).inFlight) s.wf.nodes

/-- 状态相关策略：人工门禁先 `awaitGate`，其余就绪节点 start，skip 节点 skip，
    执行中节点用当前 generation/attempt 成功完成。策略不主动 bump generation。 -/
def policy (s : LoopRunState) : LoopRunCmd :=
  match s.firstAwait with
  | some n => .awaitGate n.id
  | none =>
    match s.firstPendingReady with
    | some n => .start n.id (s.attempt n.id + 1)
    | none =>
      match s.firstPendingSkip with
      | some n => .skip n.id
      | none =>
        match s.firstInFlight with
        | some n => .complete n.id s.generation (s.attempt n.id) true
        | none => .nop

def StepStatus.isTerminal : StepStatus → Bool
  | .succeeded => true
  | .failed => true
  | .skipped => true
  | .cancelled => true
  | _ => false

def LoopRunState.allTerminal (s : LoopRunState) : Bool :=
  List.all (α := Node) s.wf.nodes (fun (x : Node) => (s.status x.id).isTerminal)

noncomputable def loopForgeSystem :
    System LoopRunState LoopRunState LoopRunCmd Unit where
  view s := s
  policy := policy
  current _ := some ()
  guard s _ c := s.guard () c
  step := step
  commit := commit
  halt s _ := s.allTerminal
  step_guard := step_guard

/-! ## 4. Human gate 的外部恢复 -/

def waiting (s : LoopRunState) : Prop :=
  ∃ n, s.nodeOf n ≠ none ∧ s.status n = .waitingApproval

noncomputable def resume (s : LoopRunState) (c : LoopRunCmd) :
    Option (LoopRunState × Unit) :=
  match c with
  | .approve _ =>
      if waiting s ∧ s.guard () c then some (s.apply c, ()) else none
  | .reject _ _ =>
      if waiting s ∧ s.guard () c then some (s.apply c, ()) else none
  | _ => none

theorem resume_waiting (s : LoopRunState) (c : LoopRunCmd)
    (s' : LoopRunState) (κ' : Unit) (h : resume s c = some (s', κ')) :
    waiting s := by
  unfold resume at h
  split at h <;> simp_all

theorem apply_wf (s : LoopRunState) (c : LoopRunCmd) :
    (s.apply c).wf = s.wf := by
  cases c <;> simp [LoopRunState.apply, LoopRunState.applyReject, LoopRunState.applyRetry]

theorem step_wf (s : LoopRunState) (κ : Unit) (c : LoopRunCmd)
    (s' : LoopRunState) (κ' : Unit) (h : step s κ c = some (s', κ')) :
    s'.wf = s.wf := by
  unfold step at h
  split at h
  · rename_i hg
    simp at h
    subst h
    exact apply_wf s c
  · simp at h

theorem commit_wf (s : LoopRunState) (c : LoopRunCmd) :
    (commit s c).wf = s.wf := rfl

theorem resume_wf (s : LoopRunState) (c : LoopRunCmd)
    (s' : LoopRunState) (κ' : Unit) (h : resume s c = some (s', κ')) :
    s'.wf = s.wf := by
  unfold resume at h
  split at h <;> simp at h
  all_goals
    obtain ⟨_, rfl⟩ := h
    exact apply_wf s _

noncomputable def loopForgeWorkflowSystem :
    WorkflowSystem Workflow LoopRunState LoopRunState LoopRunCmd Unit where
  definition s := s.wf
  system _ := loopForgeSystem
  waiting := waiting
  resume := resume
  step_definition := by
    intro s κ c s' κ' h
    exact step_wf s κ c s' κ' h
  commit_definition := by
    intro s c
    rfl
  resume_definition := by
    intro s c s' κ' h
    exact resume_wf s c s' κ' h
  resume_guard := by
    intro s c s' κ' h
    exact resume_waiting s c s' κ' h

/-! ## 5. 守卫推论与 gate 可达性 -/

theorem start_requires_ready (s : LoopRunState) (n a : Nat)
    (h : s.guard () (.start n a)) : s.readiness n = .ready :=
  h.2.2.1

/-- `awaitGate` 的守卫直接给出 pending 与 ready。 -/
theorem awaitGate_requires_pending (s : LoopRunState) (n : Nat)
    (h : s.guard () (.awaitGate n)) : s.status n = .pending :=
  h.2.1

theorem awaitGate_requires_ready (s : LoopRunState) (n : Nat)
    (h : s.guard () (.awaitGate n)) : s.readiness n = .ready :=
  h.2.2

/-- `reject` 的 target 必须是 rejector 的祖先。 -/
theorem reject_requires_ancestor (s : LoopRunState) (n target : Nat)
    (h : s.guard () (.reject n target)) : Reaches s.wf target n :=
  h.2.2.2.2.1

/-- `awaitGate` 成功执行会把目标节点置为 `waitingApproval`。 -/
theorem awaitGate_sets_waiting (s : LoopRunState) (n : Nat)
    (_h : s.guard () (.awaitGate n)) :
    (s.apply (.awaitGate n)).status n = .waitingApproval := by
  simp [LoopRunState.apply, LoopRunState.setStatus]

/-- 守卫成立时，`awaitGate` 确实可以走到 waitingApproval。 -/
theorem awaitGate_reaches_waiting (s : LoopRunState) (n : Nat)
    (h : s.guard () (.awaitGate n)) :
    ∃ s', step s () (.awaitGate n) = some (s', ()) ∧
      s'.status n = .waitingApproval ∧ waiting s' := by
  refine ⟨s.apply (.awaitGate n), ?_, awaitGate_sets_waiting s n h, ?_⟩
  · unfold step
    rw [dite_eq_left h]
  · exact ⟨n, by simpa [LoopRunState.apply, LoopRunState.nodeOf] using h.1,
      awaitGate_sets_waiting s n h⟩

/-- 具体例子：单个 human-gate 节点在初始状态下可以进入等待批准。 -/
def gateExample : LoopRunState where
  wf := { nodes := [⟨0, .allSuccess, none, true⟩], edges := [] }

theorem gateExample_ready : gateExample.readiness 0 = .ready := by
  simp [gateExample, LoopRunState.readiness, LoopRunState.incoming, classify]

theorem gateExample_await_reachable :
    ∃ s', step gateExample () (.awaitGate 0) = some (s', ()) ∧
      s'.status 0 = .waitingApproval := by
  have hg : gateExample.guard () (.awaitGate 0) := by
    simp [LoopRunState.guard, gateExample, LoopRunState.nodeOf, LoopRunState.readiness,
      LoopRunState.incoming, classify]
  obtain ⟨s', hstep, hstatus, _⟩ := awaitGate_reaches_waiting gateExample 0 hg
  exact ⟨s', hstep, hstatus⟩

/-- `complete` 的守卫就是 `shouldCommit` 加上节点存在性。 -/
theorem complete_guard_iff (s : LoopRunState) (n g a : Nat) (ok : Bool) :
    s.guard () (.complete n g a ok) ↔
      s.nodeOf n ≠ none ∧
        shouldCommit s.generation (s.status n) (s.attempt n) ⟨g, a, ok⟩ = true :=
  Iff.rfl

/-- `complete` 成功时，目标节点按 `ok` 落为 succeeded/failed。 -/
theorem complete_step_status (s : LoopRunState) (n g a : Nat) (ok : Bool)
    (h : s.guard () (.complete n g a ok)) :
    ∃ s', step s () (.complete n g a ok) = some (s', ()) ∧
      s'.status n = if ok then .succeeded else .failed := by
  refine ⟨s.apply (.complete n g a ok), ?_, ?_⟩
  · unfold step
    rw [dite_eq_left h]
  · simp [LoopRunState.apply, LoopRunState.setStatus]

theorem complete_stale_generation_rejected (s : LoopRunState)
    (n g a : Nat) (ok : Bool) (hgen : g ≠ s.generation) :
    step s () (.complete n g a ok) = none := by
  apply step_none_of_not_guard
  intro hg
  have hguard : s.nodeOf n ≠ none ∧
      shouldCommit s.generation (s.status n) (s.attempt n) ⟨g, a, ok⟩ = true := by
    simpa [LoopRunState.guard] using hg
  exact hgen (shouldCommit_true_generation s.generation (s.status n) (s.attempt n)
    ⟨g, a, ok⟩ hguard.2)

/-- 失败结果必须带当前 attempt；旧 attempt 的失败被拒绝。
    成功结果不受 attempt 限制，见 `success_ignores_attempt`。 -/
theorem complete_stale_attempt_rejected (s : LoopRunState)
    (n g a : Nat) (ok : Bool) (hok : ok = false) (hattempt : a ≠ s.attempt n) :
    step s () (.complete n g a ok) = none := by
  apply step_none_of_not_guard
  intro hg
  have hguard : s.nodeOf n ≠ none ∧
      shouldCommit s.generation (s.status n) (s.attempt n) ⟨g, a, ok⟩ = true := by
    simpa [LoopRunState.guard] using hg
  have hres := shouldCommit_true_failure_attempt s.generation (s.status n) (s.attempt n)
    ⟨g, a, ok⟩ hok hguard.2
  exact hattempt hres

/-- `complete_stale_attempt_rejected` 的具名形式：旧 attempt 的失败被拒绝。 -/
theorem complete_stale_failure_rejected (s : LoopRunState)
    (n g a : Nat) (ok : Bool) (hok : ok = false) (hattempt : a ≠ s.attempt n) :
    step s () (.complete n g a ok) = none :=
  complete_stale_attempt_rejected s n g a ok hok hattempt

/-- 晚到的成功结果在 generation 匹配且节点仍在执行时仍可提交。 -/
theorem complete_late_success_accepted (s : LoopRunState) (n g a : Nat) (ok : Bool)
    (hok : ok = true) (hg : g = s.generation) (hnode : s.nodeOf n ≠ none)
    (hin : (s.status n).inFlight = true) :
    s.guard () (.complete n g a ok) := by
  refine ⟨hnode, ?_⟩
  subst hg
  subst hok
  unfold shouldCommit
  simp [hin]

/-! ## 6. Generation 推进 -/

theorem bumpGeneration_enabled (s : LoopRunState) : s.guard () .bumpGeneration := by
  simp [LoopRunState.guard]

/-- `bumpGeneration` 严格增加 run generation。 -/
theorem bumpGeneration_increases (s : LoopRunState) :
    (s.apply .bumpGeneration).generation = s.generation + 1 := rfl

theorem bumpGeneration_step (s : LoopRunState) :
    ∃ s', step s () .bumpGeneration = some (s', ()) ∧
      s'.generation = s.generation + 1 := by
  refine ⟨s.apply .bumpGeneration, ?_, bumpGeneration_increases s⟩
  unfold step
  rw [dite_eq_left (bumpGeneration_enabled s)]

/-! ## 7. Runner 租约命令接入 run 状态 -/

theorem claimRunner_runs (s : LoopRunState) (r now ttl : Nat)
    (h : s.guard () (.claimRunner r now ttl)) :
    ∃ t', (s.apply (.claimRunner r now ttl)).runner = some t' := by
  have hb : Option.bind s.runner (fun t => t.claim r now ttl) ≠ none := by
    simpa [LoopRunState.guard] using h
  obtain ⟨t', ht'⟩ := Option.ne_none_iff_exists'.mp hb
  exact ⟨t', by simpa [LoopRunState.apply] using ht'⟩

theorem startRunner_runs (s : LoopRunState) (r : Nat)
    (h : s.guard () (.startRunner r)) :
    ∃ t', (s.apply (.startRunner r)).runner = some t' := by
  have hb : Option.bind s.runner (fun t => t.start r) ≠ none := by
    simpa [LoopRunState.guard] using h
  obtain ⟨t', ht'⟩ := Option.ne_none_iff_exists'.mp hb
  exact ⟨t', by simpa [LoopRunState.apply] using ht'⟩

theorem completeRunner_runs (s : LoopRunState) (r : Nat) (st : RunnerTaskStatus)
    (h : s.guard () (.completeRunner r st)) :
    ∃ t', (s.apply (.completeRunner r st)).runner = some t' := by
  have hb : Option.bind s.runner (fun t => t.complete r st) ≠ none := by
    simpa [LoopRunState.guard] using h
  obtain ⟨t', ht'⟩ := Option.ne_none_iff_exists'.mp hb
  exact ⟨t', by simpa [LoopRunState.apply] using ht'⟩

theorem expireRunner_runs (s : LoopRunState) (h : s.guard () .expireRunner) :
    ∃ t, s.runner = some t := by
  have hb : s.runner ≠ none := by
    simpa [LoopRunState.guard] using h
  exact Option.ne_none_iff_exists'.mp hb

/-! ## 8. 状态相关策略的进展性 -/

theorem firstAwait_spec (s : LoopRunState) (n : Node)
    (h : s.firstAwait = some n) :
    n ∈ s.wf.nodes ∧ s.status n.id = .pending ∧ s.readiness n.id = .ready ∧
      n.humanGate = true := by
  unfold LoopRunState.firstAwait at h
  have hp := List.find?_some h
  have hm := List.mem_of_find?_eq_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨hm, hp.1.1, hp.1.2, hp.2⟩

theorem firstPendingReady_spec (s : LoopRunState) (n : Node)
    (h : s.firstPendingReady = some n) :
    n ∈ s.wf.nodes ∧ s.status n.id = .pending ∧ s.readiness n.id = .ready := by
  unfold LoopRunState.firstPendingReady at h
  have hp := List.find?_some h
  have hm := List.mem_of_find?_eq_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨hm, hp.1, hp.2⟩

theorem firstPendingSkip_spec (s : LoopRunState) (n : Node)
    (h : s.firstPendingSkip = some n) :
    n ∈ s.wf.nodes ∧ s.status n.id = .pending ∧ s.readiness n.id = .skip := by
  unfold LoopRunState.firstPendingSkip at h
  have hp := List.find?_some h
  have hm := List.mem_of_find?_eq_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨hm, hp.1, hp.2⟩

theorem firstInFlight_spec (s : LoopRunState) (n : Node)
    (h : s.firstInFlight = some n) :
    n ∈ s.wf.nodes ∧ (s.status n.id).inFlight = true := by
  unfold LoopRunState.firstInFlight at h
  have hp := List.find?_some (l := s.wf.nodes)
    (p := fun x => (s.status x.id).inFlight) h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using hp⟩

theorem nodeOf_ne_none_of_mem (s : LoopRunState) {n : Node}
    (h : n ∈ s.wf.nodes) : s.nodeOf n.id ≠ none := by
  intro hnone
  exact (List.find?_eq_none.mp hnone) n h (by simp)

theorem mem_nodeIds_of_nodeOf_ne_none (s : LoopRunState) (n : Nat)
    (h : s.nodeOf n ≠ none) : ∃ x, x ∈ s.wf.nodes ∧ x.id = n := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp h
  unfold LoopRunState.nodeOf at hx
  refine ⟨x, List.mem_of_find?_eq_some hx, ?_⟩
  have hp := List.find?_some hx
  simpa using hp

theorem policy_of_await (s : LoopRunState) (n : Node)
    (h : s.firstAwait = some n) : policy s = .awaitGate n.id := by
  simp [policy, h]

theorem policy_of_start (s : LoopRunState) (n : Node)
    (h1 : s.firstAwait = none) (h2 : s.firstPendingReady = some n) :
    policy s = .start n.id (s.attempt n.id + 1) := by
  simp [policy, h1, h2]

theorem policy_of_skip (s : LoopRunState) (n : Node)
    (h1 : s.firstAwait = none) (h2 : s.firstPendingReady = none)
    (h3 : s.firstPendingSkip = some n) :
    policy s = .skip n.id := by
  simp [policy, h1, h2, h3]

theorem policy_of_complete (s : LoopRunState) (n : Node)
    (h1 : s.firstAwait = none) (h2 : s.firstPendingReady = none)
    (h3 : s.firstPendingSkip = none) (h4 : s.firstInFlight = some n) :
    policy s = .complete n.id s.generation (s.attempt n.id) true := by
  simp [policy, h1, h2, h3, h4]

theorem policy_of_nop (s : LoopRunState)
    (h1 : s.firstAwait = none) (h2 : s.firstPendingReady = none)
    (h3 : s.firstPendingSkip = none) (h4 : s.firstInFlight = none) :
    policy s = .nop := by
  simp [policy, h1, h2, h3, h4]

/-- 自动策略从不自行 bump generation：generation fence 由外部在需要时发出。 -/
theorem policy_not_bumpGeneration (s : LoopRunState) :
    policy s ≠ .bumpGeneration := by
  unfold policy
  split <;> try simp
  split <;> try simp
  split <;> try simp
  split <;> try simp

/-- 有就绪的 pending 节点时，策略给出可执行命令（进展性）。 -/
theorem policy_guard_of_pendingReady (s : LoopRunState)
    (h : ∃ n, s.nodeOf n ≠ none ∧ s.status n = .pending ∧ s.readiness n = .ready) :
    s.guard () (policy s) := by
  obtain ⟨n, hnode, hpend, hready⟩ := h
  obtain ⟨x0, hx0mem, hx0id⟩ := mem_nodeIds_of_nodeOf_ne_none s n hnode
  cases hA : s.firstAwait with
  | some x =>
      have hp := policy_of_await s x hA
      rw [hp]
      have hspec := firstAwait_spec s x hA
      exact ⟨nodeOf_ne_none_of_mem s hspec.1, hspec.2.1, hspec.2.2.1⟩
  | none =>
      have hBne : s.firstPendingReady ≠ none := by
        intro hB
        have hall := (List.find?_eq_none.mp hB) x0 hx0mem
        rw [hx0id] at hall
        simp [hpend, hready] at hall
      cases hB : s.firstPendingReady with
      | none => exact absurd hB hBne
      | some x =>
          have hp := policy_of_start s x hA hB
          rw [hp]
          have hspec := firstPendingReady_spec s x hB
          exact ⟨nodeOf_ne_none_of_mem s hspec.1, hspec.2.1, hspec.2.2, rfl⟩

/-- 有执行中的节点时，策略同样给出可执行命令。 -/
theorem policy_guard_of_inFlight (s : LoopRunState)
    (h : ∃ n, s.nodeOf n ≠ none ∧ (s.status n).inFlight = true) :
    s.guard () (policy s) := by
  obtain ⟨n, hnode, hin⟩ := h
  obtain ⟨x0, hx0mem, hx0id⟩ := mem_nodeIds_of_nodeOf_ne_none s n hnode
  cases hA : s.firstAwait with
  | some x =>
      have hp := policy_of_await s x hA
      rw [hp]
      have hspec := firstAwait_spec s x hA
      exact ⟨nodeOf_ne_none_of_mem s hspec.1, hspec.2.1, hspec.2.2.1⟩
  | none =>
      cases hB : s.firstPendingReady with
      | some x =>
          have hp := policy_of_start s x hA hB
          rw [hp]
          have hspec := firstPendingReady_spec s x hB
          exact ⟨nodeOf_ne_none_of_mem s hspec.1, hspec.2.1, hspec.2.2, rfl⟩
      | none =>
          cases hC : s.firstPendingSkip with
          | some x =>
              have hp := policy_of_skip s x hA hB hC
              rw [hp]
              have hspec := firstPendingSkip_spec s x hC
              exact ⟨nodeOf_ne_none_of_mem s hspec.1, hspec.2.1, hspec.2.2⟩
          | none =>
              have hDne : s.firstInFlight ≠ none := by
                intro hD
                have hall := (List.find?_eq_none.mp hD) x0 hx0mem
                rw [hx0id] at hall
                exact hall hin
              cases hD : s.firstInFlight with
              | none => exact absurd hD hDne
              | some x =>
                  have hp := policy_of_complete s x hA hB hC hD
                  rw [hp]
                  have hspec := firstInFlight_spec s x hD
                  refine ⟨nodeOf_ne_none_of_mem s hspec.1, ?_⟩
                  unfold shouldCommit
                  simp [hspec.2]

/-- 进展性：只要存在就绪的 pending 节点或执行中的节点，策略命令的 guard 就成立。 -/
theorem policy_guard_of_progress (s : LoopRunState)
    (h : (∃ n, s.nodeOf n ≠ none ∧ s.status n = .pending ∧ s.readiness n = .ready) ∨
         (∃ n, s.nodeOf n ≠ none ∧ (s.status n).inFlight = true)) :
    s.guard () (policy s) := by
  rcases h with h | h
  · exact policy_guard_of_pendingReady s h
  · exact policy_guard_of_inFlight s h

/-! ## 9. `run` 的有界进展性 -/

def StepStatus.weight : StepStatus → Nat
  | .pending => 2
  | .running => 1
  | .pendingInput => 1
  | _ => 0

def rankWith (nodes : List Node) (status : Nat → StepStatus) : Nat :=
  (nodes.map (fun x => (status x.id).weight)).sum

def LoopRunState.rank (s : LoopRunState) : Nat := rankWith s.wf.nodes s.status

def setStatusOn (n : Nat) (st : StepStatus) (status : Nat → StepStatus) :
    Nat → StepStatus :=
  fun x => if x = n then st else status x

theorem sum_map_le_of_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, g x ≤ f x) : (l.map g).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h a List.mem_cons_self)
        (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem sum_map_lt_of_le_of_lt {α : Type} (l : List α) (f g : α → Nat)
    (hle : ∀ x ∈ l, g x ≤ f x) (hex : ∃ x ∈ l, g x < f x) :
    (l.map g).sum < (l.map f).sum := by
  induction l with
  | nil =>
      obtain ⟨x, hx, _⟩ := hex
      simp at hx
  | cons a t ih =>
      have hle_t : ∀ x ∈ t, g x ≤ f x :=
        fun x hx => hle x (List.mem_cons_of_mem a hx)
      by_cases hstrict : g a < f a
      · simp only [List.map_cons, List.sum_cons]
        exact Nat.add_lt_add_of_lt_of_le hstrict (sum_map_le_of_le t f g hle_t)
      · have hae : g a = f a := by
          have h1 := hle a List.mem_cons_self
          omega
        obtain ⟨x, hx, hlt⟩ := hex
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact absurd hlt hstrict
        · have htail := ih hle_t ⟨x, hxt, hlt⟩
          simp only [List.map_cons, List.sum_cons, hae]
          exact Nat.add_lt_add_left htail (f a)

theorem rankWith_setStatus_lt (nodes : List Node) (status : Nat → StepStatus)
    (n : Nat) (st : StepStatus) (hmem : n ∈ nodes.map Node.id)
    (hlt : st.weight < (status n).weight) :
    rankWith nodes (setStatusOn n st status) < rankWith nodes status := by
  unfold rankWith
  apply sum_map_lt_of_le_of_lt
  · intro x _
    by_cases hxn : x.id = n
    · simp [setStatusOn, hxn]
      exact Nat.le_of_lt hlt
    · simp [setStatusOn, hxn]
  · obtain ⟨x, hx, hxid⟩ := List.mem_map.mp hmem
    refine ⟨x, hx, ?_⟩
    simp [setStatusOn, hxid, hlt]

theorem LoopRunState.rank_lt_of_status (s t : LoopRunState) (n : Nat)
    (st : StepStatus) (hst : t.status = setStatusOn n st s.status)
    (hwf : t.wf = s.wf) (hmem : n ∈ s.wf.nodes.map Node.id)
    (hlt : st.weight < (s.status n).weight) : t.rank < s.rank := by
  unfold LoopRunState.rank
  rw [hwf, hst]
  exact rankWith_setStatus_lt s.wf.nodes s.status n st hmem hlt

theorem rank_apply_start (s : LoopRunState) (n a : Nat)
    (hmem : n ∈ s.wf.nodes.map Node.id) (hpend : s.status n = .pending) :
    (s.apply (.start n a)).rank < s.rank := by
  apply LoopRunState.rank_lt_of_status (n := n) (st := .running)
  · rfl
  · simp [LoopRunState.apply]
  · exact hmem
  · rw [hpend]
    decide

theorem rank_apply_skip (s : LoopRunState) (n : Nat)
    (hmem : n ∈ s.wf.nodes.map Node.id) (hpend : s.status n = .pending) :
    (s.apply (.skip n)).rank < s.rank := by
  apply LoopRunState.rank_lt_of_status (n := n) (st := .skipped)
  · rfl
  · simp [LoopRunState.apply]
  · exact hmem
  · rw [hpend]
    decide

theorem rank_apply_await (s : LoopRunState) (n : Nat)
    (hmem : n ∈ s.wf.nodes.map Node.id) (hpend : s.status n = .pending) :
    (s.apply (.awaitGate n)).rank < s.rank := by
  apply LoopRunState.rank_lt_of_status (n := n) (st := .waitingApproval)
  · rfl
  · simp [LoopRunState.apply]
  · exact hmem
  · rw [hpend]
    decide

theorem inFlight_cases (st : StepStatus) (h : st.inFlight = true) :
    st = .running ∨ st = .pendingInput := by
  cases st <;> simp [StepStatus.inFlight] at h ⊢

theorem rank_apply_complete (s : LoopRunState) (n g a : Nat) (ok : Bool)
    (hmem : n ∈ s.wf.nodes.map Node.id) (hin : (s.status n).inFlight = true) :
    (s.apply (.complete n g a ok)).rank < s.rank := by
  apply LoopRunState.rank_lt_of_status (n := n) (st := if ok then .succeeded else .failed)
  · rfl
  · simp [LoopRunState.apply]
  · exact hmem
  · rcases inFlight_cases (s.status n) hin with hr | hi
    · rw [hr]; cases ok <;> decide
    · rw [hi]; cases ok <;> decide

/-- 策略的每条可执行命令都严格降低 rank：
    pending→running、pending→skipped、pending→waitingApproval、running→succeeded/failed。 -/
theorem policy_step_rank_decreases (s s0 : LoopRunState)
    (h : step s () (policy s) = some (s0, ())) : s0.rank < s.rank := by
  unfold step at h
  split at h
  · rename_i hg
    simp at h
    subst h
    cases hA : s.firstAwait with
    | some x =>
        have hp := policy_of_await s x hA
        rw [hp] at hg ⊢
        have hg' : s.nodeOf x.id ≠ none ∧ s.status x.id = .pending ∧
            s.readiness x.id = .ready := by
          simpa [LoopRunState.guard] using hg
        exact rank_apply_await s x.id (List.mem_map.mpr ⟨x, firstAwait_spec s x hA |>.1, rfl⟩)
          hg'.2.1
    | none =>
        cases hB : s.firstPendingReady with
        | some x =>
            have hp := policy_of_start s x hA hB
            rw [hp] at hg ⊢
            have hg' : s.nodeOf x.id ≠ none ∧ s.status x.id = .pending ∧
                s.readiness x.id = .ready ∧ s.attempt x.id + 1 = s.attempt x.id + 1 := by
              simpa [LoopRunState.guard] using hg
            exact rank_apply_start s x.id (s.attempt x.id + 1)
              (List.mem_map.mpr ⟨x, firstPendingReady_spec s x hB |>.1, rfl⟩) hg'.2.1
        | none =>
            cases hC : s.firstPendingSkip with
            | some x =>
                have hp := policy_of_skip s x hA hB hC
                rw [hp] at hg ⊢
                have hg' : s.nodeOf x.id ≠ none ∧ s.status x.id = .pending ∧
                    s.readiness x.id = .skip := by
                  simpa [LoopRunState.guard] using hg
                exact rank_apply_skip s x.id
                  (List.mem_map.mpr ⟨x, firstPendingSkip_spec s x hC |>.1, rfl⟩) hg'.2.1
            | none =>
                cases hD : s.firstInFlight with
                | some x =>
                    have hp := policy_of_complete s x hA hB hC hD
                    rw [hp] at hg ⊢
                    have hg' : s.nodeOf x.id ≠ none ∧
                        shouldCommit s.generation (s.status x.id) (s.attempt x.id)
                          ⟨s.generation, s.attempt x.id, true⟩ = true := by
                      simpa [LoopRunState.guard] using hg
                    have hin := shouldCommit_true_inFlight s.generation (s.status x.id)
                      (s.attempt x.id) ⟨s.generation, s.attempt x.id, true⟩ hg'.2
                    exact rank_apply_complete s x.id s.generation (s.attempt x.id) true
                      (List.mem_map.mpr ⟨x, firstInFlight_spec s x hD |>.1, rfl⟩) hin
                | none =>
                    have hp := policy_of_nop s hA hB hC hD
                    rw [hp] at hg
                    simp [LoopRunState.guard] at hg
  · simp at h

theorem commit_rank (s : LoopRunState) (c : LoopRunCmd) :
    (commit s c).rank = s.rank := by
  simp [commit, LoopRunState.rank, rankWith]

/-- 每次成功的 policy tick（且未 halt）都严格降低 rank。 -/
theorem loopForge_tick_rank (s s' : LoopRunState) (c : LoopRunCmd)
    (htick : loopForgeSystem.tick s = some (s', c))
    (hhalt : loopForgeSystem.halt s' c = false) : s'.rank < s.rank := by
  unfold System.tick at htick
  cases hcur : loopForgeSystem.current s with
  | none => simp [hcur] at htick
  | some κ =>
      cases hstep : loopForgeSystem.step s κ (loopForgeSystem.policy (loopForgeSystem.view s)) with
      | none => simp [hcur, hstep] at htick
      | some p =>
          obtain ⟨s0, κ0⟩ := p
          simp [hcur, hstep] at htick
          obtain ⟨rfl, rfl⟩ := htick
          have hstep' : step s () (policy s) = some (s0, ()) := by
            simpa [loopForgeSystem] using hstep
          calc
            (loopForgeSystem.commit s0 (loopForgeSystem.policy (loopForgeSystem.view s))).rank
                = s0.rank := by simp [loopForgeSystem, commit_rank]
            _ < s.rank := policy_step_rank_decreases s s0 hstep'

/-- 有界进展性：`run` 在 `rank + 1` 步内到达“无命令可执行”或一次 halt。
    不声称无条件到达所有节点终态——human gate 可能停在等人工批准。 -/
theorem loopForge_run_terminates_or_stuck (s : LoopRunState) :
    ∃ k ≤ s.rank + 1,
      loopForgeSystem.tick (loopForgeSystem.run k s) = none ∨
      (∃ s' c, loopForgeSystem.tick (loopForgeSystem.run k s) = some (s', c) ∧
        loopForgeSystem.halt s' c = true) :=
  Harness.Progress.run_terminates_of_rank loopForgeSystem LoopRunState.rank
    (fun s s' c htick hhalt => loopForge_tick_rank s s' c htick hhalt) s

/-- 显式假设版 liveness：若“无命令可执行”的状态都已全部终态，
    则 `run` 在 `rank + 1` 步内到达一次 halt 或全部终态。 -/
theorem loopForge_run_reaches_allTerminal_or_halt (s : LoopRunState)
    (hstuck : ∀ s' : LoopRunState, loopForgeSystem.tick s' = none →
      s'.allTerminal = true) :
    ∃ k ≤ s.rank + 1,
      (∃ s' c, loopForgeSystem.tick (loopForgeSystem.run k s) = some (s', c) ∧
        loopForgeSystem.halt s' c = true) ∨
      (loopForgeSystem.run k s).allTerminal = true := by
  obtain ⟨k, hk, hnone | hhalt⟩ := loopForge_run_terminates_or_stuck s
  · exact ⟨k, hk, Or.inr (hstuck _ hnone)⟩
  · exact ⟨k, hk, Or.inl hhalt⟩

/-! ## 10. 从统一定理落到 LoopForge 的性质 -/

/-- 返工只重置状态/路由/返工计数，不撤销 shared workspace 中已写入的文件。 -/
theorem reject_preserves_workspace (s : LoopRunState) (n target : Nat) :
    (s.apply (.reject n target)).workspace = s.workspace := by
  simp [LoopRunState.apply, LoopRunState.applyReject]

/-- 从指定节点重跑同样不撤销 workspace。 -/
theorem retry_preserves_workspace (s : LoopRunState) (n a : Nat) :
    (s.apply (.retry n a)).workspace = s.workspace := by
  simp [LoopRunState.apply, LoopRunState.applyRetry]

theorem approve_preserves_workspace (s : LoopRunState) (n : Nat) :
    (s.apply (.approve n)).workspace = s.workspace := by
  simp [LoopRunState.apply]

theorem reject_increments_target_rework (s : LoopRunState) (n target : Nat) :
    (s.apply (.reject n target)).rework target = s.rework target + 1 := by
  simp [LoopRunState.apply, LoopRunState.applyReject]

theorem retry_sets_attempt (s : LoopRunState) (n a : Nat) :
    (s.apply (.retry n a)).attempt n = a := by
  simp [LoopRunState.apply, LoopRunState.applyRetry, LoopRunState.setAttempt,
    LoopRunState.apply]

/-- retry 接受任意节点：失败、等待批准、取消、甚至已成功的节点都可重跑。 -/
theorem retry_accepts_succeeded (s : LoopRunState) (n a : Nat)
    (hnode : s.nodeOf n ≠ none) (hs : s.status n = .succeeded)
    (ha : a = s.attempt n + 1) : s.guard () (.retry n a) := by
  refine ⟨hnode, Or.inr (Or.inr (Or.inr hs)), ha⟩

/-- 外部命令序列保持冻结的 workflow 定义。 -/
theorem loopForge_runWith_definition (cs : List LoopRunCmd) (s : LoopRunState) :
    (loopForgeWorkflowSystem.runWith cs s).wf = s.wf :=
  Harness.WorkflowSystem.runWith_definition loopForgeWorkflowSystem cs s

/-- `loopForgeSystem` 的 step 成功时一定满足 StepForge guard。 -/
theorem loopForge_step_implies_guard (s : LoopRunState) (κ : Unit)
    (c : LoopRunCmd) (s' : LoopRunState) (κ' : Unit)
    (h : loopForgeSystem.step s κ c = some (s', κ')) :
    loopForgeSystem.guard s κ c :=
  loopForgeSystem.step_guard s κ c s' κ' h

end LoopForgeOrchestration
