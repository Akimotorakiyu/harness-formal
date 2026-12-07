import Harness.Unified

/-!
# 工作流系统：把 workflow 定义与外部恢复放进统一 `System`

`Harness.Unified.System` 假设转移关系固定、运行由 fuel 驱动。真实编排还需要：

1. **workflow-as-data**：运行状态携带一个冻结的定义 `D`，转移由该定义参数化；
2. **外部恢复**：human gate / 外部事件可以在 `waiting` 状态把系统唤醒；
3. **共享状态**：workspace、artifact、事件日志可以放在 `S` 中，由具体实例证明 frame 律。

本文件给出 1 和 2 的通用扩展；3 留给具体实例。Sub-LOOP 这类递归组合
可以直接复用 `Harness/Progress.lean` 的 `spawnRun` / `spawnRunWF`，本文件不重复。

扩展不改变 `System` 本身，而是提供一个包装：

```text
WorkflowSystem (D S C Cmd Cap)
  definition : S → D
  system     : D → System S C Cmd Cap
  waiting    : S → Prop
  resume     : S → Cmd → Option (S × Cap)
```

`toSystem` 把包装投影回统一 `System`；`runWith` 接受外部命令序列，
在 `waiting` 时走 `resume`，否则走正常的 `step`/`commit`/`halt`。
-/

namespace Harness.WorkflowSystem

open Classical
open Harness.Unified

structure WorkflowSystem (D S C Cmd Cap : Type) where
  definition : S → D
  system : D → System S C Cmd Cap
  waiting : S → Prop
  resume : S → Cmd → Option (S × Cap)
  /-- 正常一步保持冻结的 workflow 定义。 -/
  step_definition : ∀ (s : S) (κ : Cap) (c : Cmd) (s' : S) (κ' : Cap),
    (system (definition s)).step s κ c = some (s', κ') → definition s' = definition s
  /-- 提交不改变冻结的 workflow 定义。 -/
  commit_definition : ∀ (s : S) (c : Cmd),
    definition ((system (definition s)).commit s c) = definition s
  /-- 外部恢复保持冻结的 workflow 定义。 -/
  resume_definition : ∀ (s : S) (c : Cmd) (s' : S) (κ' : Cap),
    resume s c = some (s', κ') → definition s' = definition s
  /-- 外部恢复只在 `waiting` 状态发生。 -/
  resume_guard : ∀ (s : S) (c : Cmd) (s' : S) (κ' : Cap),
    resume s c = some (s', κ') → waiting s

/-- 投影回统一 `System`：转移使用 `definition s` 对应的系统。 -/
def WorkflowSystem.toSystem (w : WorkflowSystem D S C Cmd Cap) : System S (D × C) Cmd Cap where
  view s := (w.definition s, (w.system (w.definition s)).view s)
  policy p := (w.system p.1).policy p.2
  current s := (w.system (w.definition s)).current s
  guard s κ c := (w.system (w.definition s)).guard s κ c
  step s κ c := (w.system (w.definition s)).step s κ c
  commit s c := (w.system (w.definition s)).commit s c
  halt s c := (w.system (w.definition s)).halt s c
  step_guard := by
    intro s κ c s' κ' h
    exact (w.system (w.definition s)).step_guard s κ c s' κ' h

/-- 一次 `tick` 不改变冻结的 workflow 定义。 -/
theorem tick_definition (w : WorkflowSystem D S C Cmd Cap)
    (s s' : S) (c : Cmd) (h : w.toSystem.tick s = some (s', c)) :
    w.definition s' = w.definition s := by
  unfold System.tick at h
  cases hc : w.toSystem.current s with
  | none => simp [hc] at h
  | some κ =>
      cases hs : w.toSystem.step s κ (w.toSystem.policy (w.toSystem.view s)) with
      | none => simp [hc, hs] at h
      | some p =>
          obtain ⟨s0, κ0⟩ := p
          simp [hc, hs] at h
          rcases h with ⟨rfl, rfl⟩
          have hstep : w.definition s0 = w.definition s :=
            w.step_definition s κ _ s0 κ0 hs
          have hcommit : w.definition (w.toSystem.commit s0
              (w.toSystem.policy (w.toSystem.view s))) = w.definition s0 :=
            w.commit_definition s0 _
          exact hcommit.trans hstep

/-- 外部命令驱动：`waiting` 时用 `resume`，否则用显式 `Cmd` 推进。
    与 `System.run` 不同，这里不依赖 `policy`；调用者就是调度器。 -/
noncomputable def WorkflowSystem.runWith (w : WorkflowSystem D S C Cmd Cap) : List Cmd → S → S
  | [], s => s
  | c :: cs, s =>
      if _h : w.waiting s then
        match w.resume s c with
        | some (s', _) => w.runWith cs s'
        | none => s
      else
        match w.toSystem.current s with
        | none => s
        | some κ =>
            match w.toSystem.step s κ c with
            | none => s
            | some (s', _) =>
                let s'' := w.toSystem.commit s' c
                if w.toSystem.halt s'' c then s'' else w.runWith cs s''

theorem runWith_cons (w : WorkflowSystem D S C Cmd Cap)
    (c : Cmd) (cs : List Cmd) (s : S) :
    w.runWith (c :: cs) s =
      (if _h : w.waiting s then
        match w.resume s c with
        | some (s', _) => w.runWith cs s'
        | none => s
      else
        match w.toSystem.current s with
        | none => s
        | some κ =>
            match w.toSystem.step s κ c with
            | none => s
            | some (s', _) =>
                let s'' := w.toSystem.commit s' c
                if w.toSystem.halt s'' c then s'' else w.runWith cs s'') := rfl

@[simp] theorem runWith_nil (w : WorkflowSystem D S C Cmd Cap) (s : S) :
    w.runWith [] s = s := rfl

theorem runWith_waiting_some (w : WorkflowSystem D S C Cmd Cap)
    (s s' : S) (c : Cmd) (cs : List Cmd) (κ' : Cap)
    (hwait : w.waiting s) (hresume : w.resume s c = some (s', κ')) :
    w.runWith (c :: cs) s = w.runWith cs s' := by
  rw [runWith_cons]
  simp [hwait, hresume]

theorem runWith_waiting_none (w : WorkflowSystem D S C Cmd Cap)
    (s : S) (c : Cmd) (cs : List Cmd)
    (hwait : w.waiting s) (hresume : w.resume s c = none) :
    w.runWith (c :: cs) s = s := by
  rw [runWith_cons]
  simp [hwait, hresume]

theorem runWith_step (w : WorkflowSystem D S C Cmd Cap)
    (s s' : S) (c : Cmd) (cs : List Cmd) (κ κ' : Cap)
    (hwait : ¬ w.waiting s) (hcurrent : w.toSystem.current s = some κ)
    (hstep : w.toSystem.step s κ c = some (s', κ'))
    (hhalt : w.toSystem.halt (w.toSystem.commit s' c) c = false) :
    w.runWith (c :: cs) s = w.runWith cs (w.toSystem.commit s' c) := by
  rw [runWith_cons]
  simp [hwait, hcurrent, hstep, hhalt]

theorem runWith_halt (w : WorkflowSystem D S C Cmd Cap)
    (s s' : S) (c : Cmd) (cs : List Cmd) (κ κ' : Cap)
    (hwait : ¬ w.waiting s) (hcurrent : w.toSystem.current s = some κ)
    (hstep : w.toSystem.step s κ c = some (s', κ'))
    (hhalt : w.toSystem.halt (w.toSystem.commit s' c) c = true) :
    w.runWith (c :: cs) s = w.toSystem.commit s' c := by
  rw [runWith_cons]
  simp [hwait, hcurrent, hstep, hhalt]

theorem runWith_stuck (w : WorkflowSystem D S C Cmd Cap)
    (s : S) (c : Cmd) (cs : List Cmd)
    (hwait : ¬ w.waiting s) (hcurrent : w.toSystem.current s = none) :
    w.runWith (c :: cs) s = s := by
  rw [runWith_cons]
  simp [hwait, hcurrent]

theorem runWith_guard_failed (w : WorkflowSystem D S C Cmd Cap)
    (s : S) (c : Cmd) (cs : List Cmd) (κ : Cap)
    (hwait : ¬ w.waiting s) (hcurrent : w.toSystem.current s = some κ)
    (hstep : w.toSystem.step s κ c = none) :
    w.runWith (c :: cs) s = s := by
  rw [runWith_cons]
  simp [hwait, hcurrent, hstep]

/-- 外部恢复只在 `waiting` 时成功。 -/
theorem resume_only_waiting (w : WorkflowSystem D S C Cmd Cap)
    (s s' : S) (c : Cmd) (κ' : Cap)
    (h : w.resume s c = some (s', κ')) : w.waiting s :=
  w.resume_guard s c s' κ' h

/-- 整条外部命令序列保持冻结的 workflow 定义。 -/
theorem runWith_definition (w : WorkflowSystem D S C Cmd Cap) :
    ∀ (cs : List Cmd) (s : S),
      w.definition (w.runWith cs s) = w.definition s
  | [], s => rfl
  | c :: cs, s => by
      rw [runWith_cons]
      by_cases hwait : w.waiting s
      · simp only [hwait, dite_true]
        cases hresume : w.resume s c with
        | none => simp
        | some p =>
            obtain ⟨s', κ'⟩ := p
            simp
            exact (runWith_definition w cs s').trans (w.resume_definition s c s' κ' hresume)
      · simp only [hwait, dite_false]
        cases hcurrent : w.toSystem.current s with
        | none => simp
        | some κ =>
            cases hstep : w.toSystem.step s κ c with
            | none => simp [hstep]
            | some p =>
                obtain ⟨s', κ'⟩ := p
                simp [hstep]
                by_cases hhalt : w.toSystem.halt (w.toSystem.commit s' c) c
                · simp [hhalt]
                  have hstepDef : w.definition s' = w.definition s :=
                    w.step_definition s κ c s' κ' hstep
                  have hcommitDef : w.definition (w.toSystem.commit s' c) = w.definition s' :=
                    w.commit_definition s' c
                  exact hcommitDef.trans hstepDef
                · simp [hhalt]
                  have hstepDef : w.definition s' = w.definition s :=
                    w.step_definition s κ c s' κ' hstep
                  have hcommitDef : w.definition (w.toSystem.commit s' c) = w.definition s' :=
                    w.commit_definition s' c
                  exact (runWith_definition w cs (w.toSystem.commit s' c)).trans
                    (hcommitDef.trans hstepDef)

end Harness.WorkflowSystem
