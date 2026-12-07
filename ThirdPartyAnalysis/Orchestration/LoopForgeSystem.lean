import Harness.WorkflowSystem
import ThirdPartyAnalysis.Orchestration.LoopForge

/-!
# LoopForge 的统一 `System` 实例

`LoopForge.lean` 证明了 LOOP 的局部守卫：路由、汇合、返工重置、attempt 围栏、
runner 租约。本文件把这些守卫装配成 `Harness.Unified.System`：

- `S = LoopRunState`：冻结的 workflow、节点状态、attempt、generation、route、
  rework、workspace、事件；
- `Cmd`：start / complete / skip / approve / reject / retry / cancel；
- `Cap = Unit`：线性凭证放在命令里（generation + attempt），与 `taskSystem` 同构；
- `guard`：依赖/汇合就绪、generation/attempt 匹配、返工预算、gate 状态；
- `commit`：追加事件；
- `halt`：所有节点进入终态。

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
  | approve (n : Nat)
  | reject (n target : Nat)
  | retry (n attempt : Nat)
  | cancel (n : Nat)
  | nop
  deriving Repr

def LoopRunState.guard (s : LoopRunState) (_ : Unit) (c : LoopRunCmd) : Prop :=
  match c with
  | .start n a =>
      s.nodeOf n ≠ none ∧ s.status n = .pending ∧
        s.readiness n = .ready ∧ a = s.attempt n + 1
  | .complete n g a _ =>
      g = s.generation ∧ a = s.attempt n ∧
        (s.status n = .running ∨ s.status n = .pendingInput)
  | .skip n => s.nodeOf n ≠ none ∧ s.readiness n = .skip
  | .approve n => s.status n = .waitingApproval
  | .reject n target =>
      s.nodeOf n ≠ none ∧ s.nodeOf target ≠ none ∧
        s.status n = .waitingApproval ∧ target ≠ n ∧
        s.reworkAllows target ∧ ¬ Reaches s.wf n target
  | .retry n a =>
      s.nodeOf n ≠ none ∧
        (s.status n = .failed ∨ s.status n = .waitingApproval ∨ s.status n = .cancelled) ∧
        a = s.attempt n + 1
  | .cancel n =>
      s.nodeOf n ≠ none ∧
        (s.status n = .running ∨ s.status n = .waitingApproval ∨ s.status n = .pending)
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
  | .approve n => { s with status := s.setStatus n .succeeded }
  | .reject n target => s.applyReject n target
  | .retry n a => s.applyRetry n a
  | .cancel n => { s with status := s.setStatus n .cancelled }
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
  | .approve _ => 4
  | .reject _ _ => 5
  | .retry _ _ => 6
  | .cancel _ => 7
  | .nop => 0

def commit (s : LoopRunState) (c : LoopRunCmd) : LoopRunState :=
  { s with events := s.events ++ [cmdCode c] }

/-! ## 3. 调度与终止 -/

def LoopRunState.firstReady (s : LoopRunState) : Option Node :=
  List.find? (α := Node) (fun (x : Node) =>
    (s.status x.id == .pending) && (s.readiness x.id == .ready)) s.wf.nodes

def policy (s : LoopRunState) : LoopRunCmd :=
  match s.firstReady with
  | some n => .start n.id (s.attempt n.id + 1)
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
  ∃ n, s.status n = .waitingApproval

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

/-! ## 5. 从统一定理落到 LoopForge 的性质 -/

theorem start_requires_ready (s : LoopRunState) (n a : Nat)
    (h : s.guard () (.start n a)) : s.readiness n = .ready :=
  h.2.2.1

theorem complete_stale_generation_rejected (s : LoopRunState)
    (n g a : Nat) (ok : Bool) (hgen : g ≠ s.generation) :
    step s () (.complete n g a ok) = none := by
  apply step_none_of_not_guard
  intro hg
  exact hgen hg.1

theorem complete_stale_attempt_rejected (s : LoopRunState)
    (n g a : Nat) (ok : Bool) (hattempt : a ≠ s.attempt n) :
    step s () (.complete n g a ok) = none := by
  apply step_none_of_not_guard
  intro hg
  exact hattempt hg.2.1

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
