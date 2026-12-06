import Harness.Unified

/-!
# 进展性、公平性与递归终止

本文件补三类通用结果：

1. **ranking 终止**：若每个未 halt 的 tick 都让 `μ` 严格下降，则 `System.run`
   在 `μ s + 1` 步内到达 halt 或 stuck。
2. **公平性**：`fairSystem` 的 run 最终完成每个初始 id。
3. **有限深度 spawn**：递归 spawn 的深度是显式 fuel，结构递归保证有限深度内终止。
-/

namespace Harness.Progress

open Harness.Unified

/-- 当前状态没有可执行的 tick。 -/
def System.Stuck (m : System S C Cmd Cap) (s : S) : Prop := m.tick s = none

/-- 当前状态已经 halt（存在一个使 halt 为真的命令）。 -/
def System.HaltedAt (m : System S C Cmd Cap) (s : S) : Prop :=
  ∃ c, m.halt s c = true

/-- 若非 halt 的 tick 严格降低 ranking，则 `System.run` 在 ranking 范围内到达 halt 或 stuck。 -/
theorem run_terminates_within (m : System S C Cmd Cap) (μ : S → Nat)
    (hdec : ∀ s s' c, m.tick s = some (s', c) → m.halt s' c = false → μ s' < μ s) :
    ∀ n s, μ s ≤ n →
      ∃ k ≤ n,
        m.tick (m.run k s) = none ∨
        (∃ s' c, m.tick (m.run k s) = some (s', c) ∧ m.halt s' c = true) := by
  intro n
  induction n with
  | zero =>
      intro s hs
      by_cases h0 : μ s = 0
      · cases ht : m.tick s with
        | none => exact ⟨0, Nat.zero_le _, Or.inl ht⟩
        | some p =>
            obtain ⟨s', c⟩ := p
            by_cases hh : m.halt s' c = true
            · exact ⟨0, Nat.zero_le _, Or.inr ⟨s', c, ht, hh⟩⟩
            · have hh' : m.halt s' c = false := by simpa using hh
              have hlt := hdec s s' c ht hh'
              omega
      · omega
  | succ n ih =>
      intro s hs
      cases ht : m.tick s with
      | none => exact ⟨0, Nat.zero_le _, Or.inl ht⟩
      | some p =>
          obtain ⟨s', c⟩ := p
          by_cases hh : m.halt s' c = true
          · exact ⟨0, Nat.zero_le _, Or.inr ⟨s', c, ht, hh⟩⟩
          · have hh' : m.halt s' c = false := by simpa using hh
            have hlt := hdec s s' c ht hh'
            have hle : μ s' ≤ n := by omega
            obtain ⟨k, hk, hres⟩ := ih s' hle
            refine ⟨k + 1, by omega, ?_⟩
            have hrun : m.run (k + 1) s = m.run k s' := by
              simp [System.run, ht, hh']
            rw [hrun]
            exact hres

/-- ranking 终止的简洁形式。 -/
theorem run_terminates_of_rank (m : System S C Cmd Cap) (μ : S → Nat)
    (hdec : ∀ s s' c, m.tick s = some (s', c) → m.halt s' c = false → μ s' < μ s)
    (s : S) :
    ∃ k ≤ μ s + 1,
      m.tick (m.run k s) = none ∨
      (∃ s' c, m.tick (m.run k s) = some (s', c) ∧ m.halt s' c = true) :=
  run_terminates_within m μ hdec (μ s + 1) s (Nat.le_succ _)

/-! ## 公平系统实例：pending 长度是 ranking -/

theorem fair_rank_decreases (s s' : FairState) (c : BoardCmd)
    (htick : fairSystem.tick s = some (s', c))
    (hhalt : fairSystem.halt s' c = false) : s'.pending.length < s.pending.length := by
  cases hp : s.pending with
  | nil =>
      simp [fairSystem, System.tick, fairPolicy, fairStep, hp] at htick
  | cons id rest =>
      by_cases hg : fairGuard s () (.claim id 0)
      · simp [fairSystem, System.tick, fairPolicy, fairStep, hp, hg] at htick
        obtain ⟨rfl, rfl⟩ := htick
        simp
      · simp [fairSystem, System.tick, fairPolicy, fairStep, hp, hg] at htick

/-- 公平 run 的 `System.run` 终止形式：pending 长度下降。 -/
theorem fair_run_terminates_by_rank (s : FairState) :
    ∃ k ≤ s.pending.length + 1,
      fairSystem.tick (fairSystem.run k s) = none ∨
      (∃ s' c, fairSystem.tick (fairSystem.run k s) = some (s', c) ∧
        fairSystem.halt s' c = true) :=
  run_terminates_of_rank fairSystem (fun s => s.pending.length)
    fair_rank_decreases s

/-! ## 公平性：每个初始 id 最终完成 -/

/-- 公平 run 完成后，每个初始 pending 中的 id 都 completed。 -/
theorem fair_run_fair (s : FairState) (hnd : s.pending.Nodup)
    (hready : ∀ id ∈ s.pending, ∃ t, s.board.task id = some t ∧ t.canClaim 0) :
    ∀ id ∈ s.pending,
      ∃ t, (fairSystem.run s.pending.length s).board.task id = some t ∧
        t.state = .completed := by
  have hrun := fair_run_schedule s hnd hready
  intro id hid
  have hboard : (fairSystem.run s.pending.length s).board =
      s.board.schedule 0 s.pending := hrun.1
  rw [hboard]
  exact Board.schedule_completes s.board 0 s.pending hnd hready id hid

/-! ## 有限深度 spawn：结构递归终止 -/

/-- 在固定深度内递归 spawn：每个节点先跑自己的 `System.run`，再对 spawn 的子状态递归。 -/
def spawnRun (m : System S C Cmd Cap) (spawn : S → List S) (fuel : S → Nat) :
    Nat → S → List S
  | 0, s => [m.run (fuel s) s]
  | n + 1, s =>
      m.run (fuel s) s ::
        (spawn s).flatMap (fun s' => spawnRun m spawn fuel n s')

@[simp] theorem spawnRun_zero (m : System S C Cmd Cap) (spawn : S → List S)
    (fuel : S → Nat) (s : S) :
    spawnRun m spawn fuel 0 s = [m.run (fuel s) s] := rfl

theorem spawnRun_succ (m : System S C Cmd Cap) (spawn : S → List S)
    (fuel : S → Nat) (n : Nat) (s : S) :
    spawnRun m spawn fuel (n + 1) s =
      m.run (fuel s) s ::
        (spawn s).flatMap (fun s' => spawnRun m spawn fuel n s') := rfl

/-- 有限深度 spawn 的结果非空：递归在结构上终止。 -/
theorem spawnRun_length_pos (m : System S C Cmd Cap) (spawn : S → List S)
    (fuel : S → Nat) (n : Nat) (s : S) :
    0 < (spawnRun m spawn fuel n s).length := by
  cases n with
  | zero => simp [spawnRun]
  | succ n => simp [spawnRun]


/-! ## Well-founded spawn：无界但良基的递归 -/

/-- 若 spawn 关系良基，递归 spawn 的终止由 `WellFounded.fix` 保证。 -/
noncomputable def spawnRunWF (m : System S C Cmd Cap) (spawn : S → List S)
    (h : WellFounded (fun s' s => s' ∈ spawn s)) (fuel : S → Nat) (s : S) : List S :=
  h.fix (C := fun _ => List S)
    (fun s rec =>
      m.run (fuel s) s ::
        (spawn s).attach.flatMap (fun x => rec x.1 x.2))
    s

theorem spawnRunWF_unfold (m : System S C Cmd Cap) (spawn : S → List S)
    (h : WellFounded (fun s' s => s' ∈ spawn s)) (fuel : S → Nat) (s : S) :
    spawnRunWF m spawn h fuel s =
      m.run (fuel s) s ::
        (spawn s).attach.flatMap (fun x => spawnRunWF m spawn h fuel x.1) := by
  unfold spawnRunWF
  rw [WellFounded.fix_eq]

/-- 良基 spawn 的结果至少包含当前节点的局部运行。 -/
theorem spawnRunWF_length_pos (m : System S C Cmd Cap) (spawn : S → List S)
    (h : WellFounded (fun s' s => s' ∈ spawn s)) (fuel : S → Nat) (s : S) :
    0 < (spawnRunWF m spawn h fuel s).length := by
  rw [spawnRunWF_unfold]
  simp


/-! ## 为什么「任意 policy 都终止」不能无条件证明 -/

/-- 永远执行、永不 halt 的极小系统。 -/
def loopSystem : System Unit Unit Unit Unit where
  view _ := ()
  policy _ := ()
  current _ := some ()
  guard _ _ _ := True
  step s _ _ := some (s, ())
  commit s _ := s
  halt _ _ := false
  step_guard := by intro s κ c s' κ' h; trivial

@[simp] theorem loopSystem_tick : loopSystem.tick () = some ((), ()) := rfl

theorem loopSystem_run (n : Nat) : loopSystem.run n () = () := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [System.run_succ, loopSystem_tick]

/-- 无条件终止命题。 -/
def AlwaysHalts (m : System Unit Unit Unit Unit) : Prop :=
  ∃ k, m.tick (m.run k ()) = none ∨
    (∃ s' c, m.tick (m.run k ()) = some (s', c) ∧ m.halt s' c = true)

theorem loopSystem_not_alwaysHalts : ¬ AlwaysHalts loopSystem := by
  rintro ⟨k, h | ⟨s', c, htick, hhalt⟩⟩
  · rw [loopSystem_run] at h
    cases h
  · rw [loopSystem_run] at htick
    simp [loopSystem] at hhalt

/-- 因此不存在「任意 System 都终止」的无条件定理。 -/
theorem not_all_systems_halt : ¬ ∀ m : System Unit Unit Unit Unit, AlwaysHalts m := by
  intro h
  exact loopSystem_not_alwaysHalts (h loopSystem)

end Harness.Progress


