import Harness.Async
import ThirdPartyAnalysis.Orchestration.LoopForgeSystem

/-!
# LoopForge 并行分支的异步调度

`LoopForgeSystem.lean` 给出一个 run-level `System`，但一次只走一个命令。
真实 LOOP 会并行推进互不依赖的节点，汇合点等上游完成。

本文件用 `Harness.Async.SharedAsyncSystem` 把每个节点看成一个组件：

- 共享全局状态 `G = LoopRunState`（workflow、status、attempt、workspace、events）；
- 本地状态 `L = Unit`（节点状态已经在全局 run 里）；
- 组件 `branchSystem n` 只接受目标为 `n` 的命令，并复用 `LoopRunState.guard`/`apply`；
- 调度器 `runSchedule` 按 `(node, cmd)` 序列推进，未选中的节点 status 不变。

关键性质：

- `runStep_guard`：每一步成功都满足对应 guard；
- `runStep_status_other`：local 命令只改变目标节点，不改其他节点的 status；
- `runSchedule_status_untouched`：没有被调度到的分支 status 完全不变；
- `runSchedule_wf`：整条 schedule 保持冻结的 workflow 快照；
- `readiness_ready_has_selected`：ready 汇合点至少有一条选中上游边。
-/

namespace LoopForgeOrchestration

open Classical
open Harness.Unified
open Harness.Async

/-! ## 1. 命令目标与 local 分类 -/

def LoopRunCmd.node? : LoopRunCmd → Option Nat
  | .start n _ => some n
  | .complete n _ _ _ => some n
  | .skip n => some n
  | .awaitGate n => some n
  | .approve n => some n
  | .reject n _ => some n
  | .retry n _ => some n
  | .cancel n => some n
  | .bumpGeneration => none
  | .claimRunner _ _ _ => none
  | .startRunner _ => none
  | .completeRunner _ _ => none
  | .expireRunner => none
  | .nop => none

/-- local 命令只修改目标节点；reject/retry 会重置一个后缀，因而不是 local。 -/
def LoopRunCmd.isLocal : LoopRunCmd → Bool
  | .start _ _ => true
  | .complete _ _ _ _ => true
  | .skip _ => true
  | .awaitGate _ => true
  | .approve _ => true
  | .cancel _ => true
  | .reject _ _ => false
  | .retry _ _ => false
  | .bumpGeneration => false
  | .claimRunner _ _ _ => false
  | .startRunner _ => false
  | .completeRunner _ _ => false
  | .expireRunner => false
  | .nop => false

/-! ## 2. 节点组件与共享异步系统 -/

noncomputable def branchStep (n : Nat) (p : LoopRunState × Unit) (_ : Unit) (c : LoopRunCmd) :
    Option ((LoopRunState × Unit) × Unit) :=
  if _h : c.node? = some n ∧ p.1.guard () c then
    some ((p.1.apply c, ()), ())
  else none

theorem branchStep_guard (n : Nat) (p p' : LoopRunState × Unit)
    (κ κ' : Unit) (c : LoopRunCmd) (h : branchStep n p κ c = some (p', κ')) :
    c.node? = some n ∧ p.1.guard () c := by
  unfold branchStep at h
  split at h
  · rename_i hg
    exact hg
  · simp at h

noncomputable def branchSystem (n : Nat) :
    System (LoopRunState × Unit) Unit LoopRunCmd Unit where
  view _ := ()
  policy _ := .nop
  current _ := some ()
  guard p _ c := c.node? = some n ∧ p.1.guard () c
  step := branchStep n
  commit p c := (commit p.1 c, ())
  halt p _ := p.1.allTerminal
  step_guard := by
    intro p κ c p' κ' h
    exact branchStep_guard n p p' κ κ' c h

noncomputable def loopAsync : SharedAsyncSystem LoopRunState Unit Unit LoopRunCmd Unit :=
  { comp := fun n => some (branchSystem n) }

/-! ## 3. 调度器与单步性质 -/

/-- 外部调度器给节点 `i` 一个命令；成功时提交并返回新的全局 run 状态。 -/
noncomputable def runStep (s : LoopRunState) (i : Nat) (c : LoopRunCmd) :
    Option LoopRunState :=
  if _h : c.node? = some i ∧ s.guard () c then
    some (commit (s.apply c) c)
  else none

/-- `runStep` 就是 `SharedAsyncSystem.stepWith` 在共享状态上的投影。 -/
theorem runStep_eq_stepWith (s : LoopRunState) (i : Nat) (c : LoopRunCmd) :
    (loopAsync.stepWith { shared := s, localState := fun _ => () } i c).map
        (fun s' => s'.shared) = runStep s i c := by
  unfold runStep SharedAsyncSystem.stepWith
  simp [loopAsync, branchSystem, branchStep, commit]
  split <;> simp_all

theorem runStep_guard (s s' : LoopRunState) (i : Nat) (c : LoopRunCmd)
    (h : runStep s i c = some s') :
    c.node? = some i ∧ s.guard () c := by
  unfold runStep at h
  split at h
  · rename_i hg
    exact hg
  · simp at h

theorem runStep_wf (s s' : LoopRunState) (i : Nat) (c : LoopRunCmd)
    (h : runStep s i c = some s') : s'.wf = s.wf := by
  unfold runStep at h
  split at h
  · simp at h
    subst h
    rw [commit_wf]
    exact apply_wf s c
  · simp at h

theorem commit_status (s : LoopRunState) (c : LoopRunCmd) :
    (commit s c).status = s.status := rfl

theorem setStatus_other (s : LoopRunState) (n : Nat) (st : StepStatus) (j : Nat)
    (h : j ≠ n) : (s.setStatus n st) j = s.status j := by
  simp [LoopRunState.setStatus, h]

theorem apply_status_other (s : LoopRunState) (c : LoopRunCmd) (i j : Nat)
    (hcmd : c.node? = some i) (hij : j ≠ i) (hlocal : c.isLocal = true) :
    (s.apply c).status j = s.status j := by
  cases c with
  | start n a =>
      simp [LoopRunCmd.node?] at hcmd
      have hjn : j ≠ n := by
        intro h
        exact hij (by simpa [hcmd] using h)
      simp [LoopRunState.apply, setStatus_other s n .running j hjn]
  | complete n g a ok =>
      simp [LoopRunCmd.node?] at hcmd
      have hjn : j ≠ n := by
        intro h
        exact hij (by simpa [hcmd] using h)
      simp [LoopRunState.apply, setStatus_other s n (if ok then .succeeded else .failed) j hjn]
  | skip n =>
      simp [LoopRunCmd.node?] at hcmd
      have hjn : j ≠ n := by
        intro h
        exact hij (by simpa [hcmd] using h)
      simp [LoopRunState.apply, setStatus_other s n .skipped j hjn]
  | awaitGate n =>
      simp [LoopRunCmd.node?] at hcmd
      have hjn : j ≠ n := by
        intro h
        exact hij (by simpa [hcmd] using h)
      simp [LoopRunState.apply, setStatus_other s n .waitingApproval j hjn]
  | approve n =>
      simp [LoopRunCmd.node?] at hcmd
      have hjn : j ≠ n := by
        intro h
        exact hij (by simpa [hcmd] using h)
      simp [LoopRunState.apply, setStatus_other s n .succeeded j hjn]
  | cancel n =>
      simp [LoopRunCmd.node?] at hcmd
      have hjn : j ≠ n := by
        intro h
        exact hij (by simpa [hcmd] using h)
      simp [LoopRunState.apply, setStatus_other s n .cancelled j hjn]
  | reject n target => simp [LoopRunCmd.isLocal] at hlocal
  | retry n a => simp [LoopRunCmd.isLocal] at hlocal
  | bumpGeneration => simp [LoopRunCmd.isLocal] at hlocal
  | claimRunner r now ttl => simp [LoopRunCmd.isLocal] at hlocal
  | startRunner r => simp [LoopRunCmd.isLocal] at hlocal
  | completeRunner r st => simp [LoopRunCmd.isLocal] at hlocal
  | expireRunner => simp [LoopRunCmd.isLocal] at hlocal
  | nop => simp [LoopRunCmd.isLocal] at hlocal

theorem runStep_status_other (s s' : LoopRunState) (i j : Nat) (c : LoopRunCmd)
    (hij : j ≠ i) (hlocal : c.isLocal = true) (h : runStep s i c = some s') :
    s'.status j = s.status j := by
  have hguard := runStep_guard s s' i c h
  have hstep : runStep s i c = some (commit (s.apply c) c) := by
    unfold runStep
    exact dite_eq_left hguard
  rw [hstep] at h
  simp at h
  subst h
  rw [commit_status]
  exact apply_status_other s c i j hguard.1 hij hlocal

/-! ## 4. 调度序列 -/

noncomputable def runSchedule (s : LoopRunState) :
    List (Nat × LoopRunCmd) → LoopRunState
  | [] => s
  | (i, c) :: rest =>
      match runStep s i c with
      | none => s
      | some s' => runSchedule s' rest

theorem runSchedule_wf (s : LoopRunState) (schedule : List (Nat × LoopRunCmd)) :
    (runSchedule s schedule).wf = s.wf := by
  induction schedule generalizing s with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨i, c⟩ := p
      unfold runSchedule
      cases hs : runStep s i c with
      | none => simp
      | some s' =>
          simp
          exact (ih s').trans (runStep_wf s s' i c hs)

/-- 调度没有碰到的节点，status 完全不变。 -/
theorem runSchedule_status_untouched (s : LoopRunState)
    (schedule : List (Nat × LoopRunCmd)) (j : Nat)
    (h : ∀ p ∈ schedule, p.1 ≠ j ∧ p.2.isLocal = true) :
    (runSchedule s schedule).status j = s.status j := by
  induction schedule generalizing s with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨i, c⟩ := p
      simp only [List.mem_cons, forall_eq_or_imp] at h
      obtain ⟨⟨hij', hlocal'⟩, hrest'⟩ := h
      unfold runSchedule
      cases hs : runStep s i c with
      | none => simp
      | some s' =>
          simp
          have hneq : j ≠ i := fun hji => hij' hji.symm
          have hlocal : s'.status j = s.status j :=
            runStep_status_other s s' i j c hneq hlocal' hs
          have hrest : ∀ p ∈ rest, p.1 ≠ j ∧ p.2.isLocal = true := by
            intro p hp
            exact hrest' p hp
          exact (ih s' hrest).trans hlocal

/-! ## 5. 汇合语义 -/

/-- ready 的汇合节点，如果非空，一定至少有一条选中上游边。 -/
theorem readiness_ready_has_selected (s : LoopRunState) (n : Nat)
    (h : s.readiness n = .ready) :
    s.incoming n = [] ∨ (s.incoming n).any EdgeOutcome.isSelected = true :=
  classify_ready_has_selected (s.incoming n) (s.joinRuleOf n) h

/-- 调度器启动一个节点时，该节点必须已经 ready。 -/
theorem runStep_start_ready (s s' : LoopRunState) (i a : Nat)
    (h : runStep s i (.start i a) = some s') :
    s.readiness i = .ready :=
  start_requires_ready s i a (runStep_guard s s' i (.start i a) h).2

/-- 调度器执行 awaitGate 后，目标节点确实进入等待批准。 -/
theorem runStep_await_waiting (s s' : LoopRunState) (i : Nat)
    (h : runStep s i (.awaitGate i) = some s') :
    s'.status i = .waitingApproval := by
  have hguard := (runStep_guard s s' i (.awaitGate i) h).2
  have hstep : runStep s i (.awaitGate i) = some (commit (s.apply (.awaitGate i)) (.awaitGate i)) := by
    unfold runStep
    exact dite_eq_left (runStep_guard s s' i (.awaitGate i) h)
  rw [hstep] at h
  simp at h
  subst h
  rw [commit_status]
  exact awaitGate_sets_waiting s i hguard

end LoopForgeOrchestration
