import Harness.Orchestration

/-! T3 Code 的编排设计：控制平面、delegated subagent、权限继承、
停止级联、event-sourced orchestrator、handoff 预算。

关键不变量：
- delegated subagent 的权限不得超过父 thread；
- 停止父 thread 会停止其整棵子树，且不影响无关线程；
- ack 表示 intent 已提交；effect 必须发生在 commit 之后；
- provider turn 结束（run completed）可以先于 checkpoint 提交；
- handoff 历史不超过 cap，新 prompt 不被历史预算截断。
-/

namespace T3CodeOrchestration

open Harness.Orchestration

structure Thread where
  id : Nat
  permission : Grant
  /-- 父线程 id；`none` 表示这是独立的根线程。 -/
  parent : Option Nat := none
  stopped : Bool := false
  deriving Repr

/-! ## 停止级联

`Thread.parent` 构成一棵树。`stopSubtree` 先停止根，然后用列表长度作为
轮数上限逐层向下传播，因此停止父线程会停止整棵子树；没有父链连到根的
线程不会被波及。 -/

/-- 若本线程已停止、或其父线程已被停止，则标记为停止；其余保持不变。 -/
def stopIfParentStopped (ts : List Thread) (t : Thread) : Thread :=
  if t.stopped ||
      (match t.parent with
        | some pid => ts.any (fun p => p.id = pid && p.stopped)
        | none => false) then
    { t with stopped := true }
  else t

/-- 向前传播一轮停止标记。 -/
def closeStep (ts : List Thread) : List Thread :=
  ts.map (stopIfParentStopped ts)

/-- 先停止根，再迭代 `n` 轮 `closeStep`，覆盖深度 `n` 以内的后代。 -/
def stopSubtreeN (ts : List Thread) (root : Nat) : Nat → List Thread
  | 0 => ts.map (fun t => if t.id = root then { t with stopped := true } else t)
  | n + 1 => closeStep (stopSubtreeN ts root n)

/-- 停止 `root` 的整棵子树（列表长度作为级联轮数上限）。 -/
def stopSubtree (ts : List Thread) (root : Nat) : List Thread :=
  stopSubtreeN ts root ts.length

/-- 对一组根线程分别停止整棵子树。 -/
def stopAll (ts : List Thread) : List Nat → List Thread
  | [] => ts
  | r :: rs => stopSubtree (stopAll ts rs) r

theorem stopIfParentStopped_id (ts : List Thread) (t : Thread) :
    (stopIfParentStopped ts t).id = t.id ∧
      (stopIfParentStopped ts t).parent = t.parent := by
  unfold stopIfParentStopped
  by_cases h : (t.stopped ||
      (match t.parent with
        | some pid => ts.any (fun p => p.id = pid && p.stopped)
        | none => false)) = true
  · simp [h]
  · have hf : (t.stopped ||
        (match t.parent with
          | some pid => ts.any (fun p => p.id = pid && p.stopped)
          | none => false)) = false := by simpa using h
    simp [hf]

theorem stopIfParentStopped_stopped (ts : List Thread) (t : Thread)
    (h : t.stopped = true) :
    (stopIfParentStopped ts t).stopped = true := by
  unfold stopIfParentStopped
  have hcond : (t.stopped ||
      (match t.parent with
        | some pid => ts.any (fun p => p.id = pid && p.stopped)
        | none => false)) = true := by simp [h]
  simp [hcond]

/-! ### 成员与字段在级联中保持 -/

theorem closeStep_mem (ts : List Thread) (t : Thread) (ht : t ∈ ts) :
    ∃ t' ∈ closeStep ts, t'.id = t.id ∧ t'.parent = t.parent := by
  refine ⟨stopIfParentStopped ts t, List.mem_map.mpr ⟨t, ht, rfl⟩,
    (stopIfParentStopped_id ts t).1, (stopIfParentStopped_id ts t).2⟩

theorem stopSubtreeN_mem (ts : List Thread) (root n : Nat) (t : Thread)
    (ht : t ∈ ts) :
    ∃ t' ∈ stopSubtreeN ts root n, t'.id = t.id ∧ t'.parent = t.parent := by
  induction n with
  | zero =>
      refine ⟨if t.id = root then { t with stopped := true } else t, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨t, ht, rfl⟩
      · split <;> exact ⟨rfl, rfl⟩
  | succ n ih =>
      obtain ⟨t', ht', hid, hpar⟩ := ih
      obtain ⟨t'', ht'', hid', hpar'⟩ := closeStep_mem (stopSubtreeN ts root n) t' ht'
      exact ⟨t'', ht'', hid'.trans hid, hpar'.trans hpar⟩

/-! ### 停止根与后代 -/

theorem stopSubtreeN_marks_root (ts : List Thread) (root n : Nat) (t : Thread)
    (ht : t ∈ ts) (hid : t.id = root) :
    ∃ t' ∈ stopSubtreeN ts root n, t'.id = t.id ∧ t'.stopped = true := by
  induction n with
  | zero =>
      refine ⟨{ t with stopped := true }, ?_, rfl, rfl⟩
      exact List.mem_map.mpr ⟨t, ht, by simp [hid]⟩
  | succ n ih =>
      obtain ⟨t', ht', hid', hst'⟩ := ih
      refine ⟨stopIfParentStopped (stopSubtreeN ts root n) t',
        List.mem_map.mpr ⟨t', ht', rfl⟩, ?_,
        stopIfParentStopped_stopped _ t' hst'⟩
      exact (stopIfParentStopped_id _ t').1.trans hid'

theorem stopSubtree_mem (ts : List Thread) (root : Nat) (t : Thread) (ht : t ∈ ts) :
    ∃ t' ∈ stopSubtree ts root, t'.id = t.id := by
  obtain ⟨t', ht', hid, _⟩ := stopSubtreeN_mem ts root ts.length t ht
  exact ⟨t', ht', hid⟩

theorem stopSubtree_marks_root (ts : List Thread) (root : Nat) (t : Thread)
    (ht : t ∈ ts) (hid : t.id = root) :
    ∃ t' ∈ stopSubtree ts root, t'.id = t.id ∧ t'.stopped = true :=
  stopSubtreeN_marks_root ts root ts.length t ht hid

/-- 已停止的线程在后续级联中保持停止。 -/
theorem stopSubtreeN_preserves_stopped (ts : List Thread) (root n : Nat) (t : Thread)
    (ht : t ∈ ts) (hstop : t.stopped = true) :
    ∃ t' ∈ stopSubtreeN ts root n, t'.id = t.id ∧ t'.stopped = true := by
  induction n with
  | zero =>
      refine ⟨if t.id = root then { t with stopped := true } else t, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨t, ht, rfl⟩
      · split <;> simp_all
  | succ n ih =>
      obtain ⟨t', ht', hid, hst'⟩ := ih
      refine ⟨stopIfParentStopped (stopSubtreeN ts root n) t',
        List.mem_map.mpr ⟨t', ht', rfl⟩, ?_,
        stopIfParentStopped_stopped _ t' hst'⟩
      exact (stopIfParentStopped_id _ t').1.trans hid

theorem stopSubtree_preserves_stopped (ts : List Thread) (root : Nat) (t : Thread)
    (ht : t ∈ ts) (hstop : t.stopped = true) :
    ∃ t' ∈ stopSubtree ts root, t'.id = t.id ∧ t'.stopped = true :=
  stopSubtreeN_preserves_stopped ts root ts.length t ht hstop

/-- 父线程已停止时，其子线程被下一轮 `closeStep` 标记为停止。 -/
theorem closeStep_marks_child (ts : List Thread) (t p : Thread)
    (ht : t ∈ ts) (hp : p ∈ ts) (hpar : t.parent = some p.id)
    (hps : p.stopped = true) :
    ∃ t' ∈ closeStep ts, t'.id = t.id ∧ t'.stopped = true := by
  refine ⟨stopIfParentStopped ts t, List.mem_map.mpr ⟨t, ht, rfl⟩,
    (stopIfParentStopped_id ts t).1, ?_⟩
  unfold stopIfParentStopped
  have hany : ts.any (fun q => q.id = p.id && q.stopped) = true :=
    List.any_eq_true.mpr ⟨p, hp, by simp [hps]⟩
  have hcond : (t.stopped ||
      (match t.parent with
        | some pid => ts.any (fun p => p.id = pid && p.stopped)
        | none => false)) = true := by
    rw [hpar]
    simp [hany]
  simp [hcond]

/-- `t` 是 `root` 的后代，且父链深度为 `k`。 -/
inductive Thread.Within (ts : List Thread) (root : Nat) : Nat → Thread → Prop
  | root (t : Thread) (ht : t ∈ ts) (hid : t.id = root) : Within ts root 0 t
  | child (k : Nat) (t p : Thread) (ht : t ∈ ts)
      (hpar : t.parent = some p.id) (hp : Within ts root k p) :
      Within ts root (k + 1) t

/-- 经过 `n` 轮级联，深度不超过 `n` 的后代都被停止。 -/
theorem stopSubtreeN_marks_descendant (ts : List Thread) (root n k : Nat) (t : Thread)
    (h : Thread.Within ts root k t) (hk : k ≤ n) :
    ∃ t' ∈ stopSubtreeN ts root n, t'.id = t.id ∧ t'.stopped = true := by
  induction h generalizing n with
  | root t ht hid => exact stopSubtreeN_marks_root ts root n t ht hid
  | child k t p ht hpar hp ih =>
      cases n with
      | zero => omega
      | succ m =>
          have hk' : k ≤ m := by omega
          obtain ⟨p', hp'mem, hp'id, hp'stop⟩ := ih m hk'
          obtain ⟨t₀, ht₀, ht₀id, ht₀par⟩ := stopSubtreeN_mem ts root m t ht
          have hpar₀ : t₀.parent = some p'.id := by
            rw [ht₀par, hpar, hp'id]
          obtain ⟨t'', ht'', ht''id, ht''stop⟩ :=
            closeStep_marks_child (stopSubtreeN ts root m) t₀ p' ht₀ hp'mem hpar₀ hp'stop
          exact ⟨t'', ht'', by rw [ht''id, ht₀id], ht''stop⟩

/-- 停止父线程的子树会停止深度小于列表长度的所有后代。 -/
theorem stopSubtree_marks_descendant (ts : List Thread) (root k : Nat) (t : Thread)
    (h : Thread.Within ts root k t) (hk : k < ts.length) :
    ∃ t' ∈ stopSubtree ts root, t'.id = t.id ∧ t'.stopped = true :=
  stopSubtreeN_marks_descendant ts root ts.length k t h (Nat.le_of_lt hk)

/-- 停止父线程会同时停止父与子。 -/
theorem stop_parent_and_child (ts : List Thread) (p c : Thread)
    (hp : p ∈ ts) (hc : c ∈ ts) (hpar : c.parent = some p.id) :
    (∃ p' ∈ stopSubtree ts p.id, p'.id = p.id ∧ p'.stopped = true) ∧
    (∃ c' ∈ stopSubtree ts p.id, c'.id = c.id ∧ c'.stopped = true) := by
  constructor
  · exact stopSubtree_marks_root ts p.id p hp rfl
  · have hwithin : Thread.Within ts p.id 1 c :=
      Thread.Within.child 0 c p hc hpar (Thread.Within.root p hp rfl)
    have hlen : 1 ≤ ts.length := by
      have hpos := List.length_pos_of_mem hc
      omega
    exact stopSubtreeN_marks_descendant ts p.id ts.length 1 c hwithin hlen

/-- 没有父链连到被停止根的无关联线程不会被停止。 -/
theorem stopSubtreeN_does_not_stop_unrelated (ts : List Thread) (root n : Nat)
    (u : Thread) (hu : u ∈ ts) (hne : u.id ≠ root) (hpar : u.parent = none)
    (hstop : u.stopped = false) :
    ∃ u' ∈ stopSubtreeN ts root n, u'.id = u.id ∧
      u'.parent = none ∧ u'.stopped = false := by
  induction n with
  | zero =>
      refine ⟨u, ?_, rfl, hpar, hstop⟩
      exact List.mem_map.mpr ⟨u, hu, by simp [hne]⟩
  | succ n ih =>
      obtain ⟨u', hu', hid, hpar', hstop'⟩ := ih
      have hcond : (u'.stopped ||
          (match u'.parent with
            | some pid =>
                (stopSubtreeN ts root n).any (fun p => p.id = pid && p.stopped)
            | none => false)) = false := by
        rw [hstop', hpar']
        simp
      have heq : stopIfParentStopped (stopSubtreeN ts root n) u' = u' := by
        unfold stopIfParentStopped
        simp [hcond]
      refine ⟨u', ?_, hid, hpar', hstop'⟩
      show u' ∈ closeStep (stopSubtreeN ts root n)
      unfold closeStep
      exact List.mem_map.mpr ⟨u', hu', heq⟩

/-- 停止 `p` 的子树不会停止与 `p` 无关的根线程 `u`。 -/
theorem stopSubtree_does_not_stop_unrelated (ts : List Thread) (p u : Thread)
    (hu : u ∈ ts) (hne : u.id ≠ p.id) (hpar : u.parent = none)
    (hstop : u.stopped = false) :
    ∃ u' ∈ stopSubtree ts p.id, u'.id = u.id ∧ u'.stopped = false := by
  obtain ⟨u', hu', hid, _, hstop'⟩ :=
    stopSubtreeN_does_not_stop_unrelated ts p.id ts.length u hu hne hpar hstop
  exact ⟨u', hu', hid, hstop'⟩

theorem stopAll_mem (ts : List Thread) (roots : List Nat) (t : Thread)
    (ht : t ∈ ts) :
    ∃ t' ∈ stopAll ts roots, t'.id = t.id := by
  induction roots generalizing ts t with
  | nil => exact ⟨t, ht, rfl⟩
  | cons r rs ih =>
      obtain ⟨u, hu, hid⟩ := ih ts t ht
      obtain ⟨u', hu', hid'⟩ := stopSubtree_mem (stopAll ts rs) r u hu
      exact ⟨u', hu', hid'.trans hid⟩

theorem stopAll_marks (ts : List Thread) (roots : List Nat) (t : Thread)
    (ht : t ∈ ts) (hid : t.id ∈ roots) :
    ∃ t' ∈ stopAll ts roots, t'.id = t.id ∧ t'.stopped = true := by
  induction roots generalizing ts with
  | nil => simp at hid
  | cons r rs ih =>
      simp at hid
      rcases hid with hid | hid
      · obtain ⟨u, hu, huid⟩ := stopAll_mem ts rs t ht
        obtain ⟨u', hu', huid', hustop⟩ :=
          stopSubtree_marks_root (stopAll ts rs) r u hu (by rw [huid, hid])
        exact ⟨u', hu', by rw [huid', huid], hustop⟩
      · obtain ⟨u, hu, huid, hustop⟩ := ih ts ht hid
        obtain ⟨u', hu', huid', hustop'⟩ :=
          stopSubtree_preserves_stopped (stopAll ts rs) r u hu hustop
        exact ⟨u', hu', by rw [huid', huid], hustop'⟩

/-! ## 权限继承 -/

/-- 委派创建的子线程权限必须在父权限之内。 -/
def delegate (parent : Thread) (childId : Nat) (perm : Grant)
    (_h : perm.le parent.permission) : Thread :=
  { id := childId, permission := perm, parent := some parent.id, stopped := false }

theorem delegated_permission_subset (parent : Thread) (childId : Nat) (perm : Grant)
    (h : perm.le parent.permission) :
    (delegate parent childId perm h).permission.le parent.permission := h

theorem delegated_permission_read (parent : Thread) (childId : Nat) (perm : Grant)
    (h : perm.le parent.permission) :
    (delegate parent childId perm h).permission.read = true → parent.permission.read = true :=
  (child_permission_subset h).1

theorem delegated_parent (parent : Thread) (childId : Nat) (perm : Grant)
    (h : perm.le parent.permission) :
    (delegate parent childId perm h).parent = some parent.id := rfl

/-! ## Event source：ack 先于 effect -/

/-- 控制平面的命令提交：ack 只表示 intent 已提交。 -/
def emptyJournal : Journal := {}

theorem t3_ack_after_commit (c : Command) :
    (emptyJournal.commit c).acked c :=
  commit_acked emptyJournal c

/-- 任意 journal 上，只有 command 已提交才能应用它的 effect。 -/
theorem t3_effect_requires_commit (j : Journal) (c : Command) (j' : Journal)
    (h : j.applyEffect c = some j') : j.acked c :=
  apply_effect_requires_commit j c j' h

/-- 先提交再应用 effect 是可行的（非空实例，并非空真）。 -/
theorem t3_effect_applicable_after_commit (c : Command) :
    ∃ j', (emptyJournal.commit c).applyEffect c = some j' := by
  refine ⟨{ events := [Event.committed c, Event.effect c] }, ?_⟩
  simp [Journal.applyEffect, Journal.commit, emptyJournal]

/-- 具体的 effect-after-commit：提交后的 journal 上 effect 才能生效。 -/
theorem t3_effect_after_commit (c : Command) (j' : Journal)
    (h : (emptyJournal.commit c).applyEffect c = some j') :
    (emptyJournal.commit c).acked c :=
  t3_effect_requires_commit _ c j' h

/-! ## Run 与 checkpoint 的两个里程碑 -/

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
