import Harness.WorkflowSystem
import ThirdPartyAnalysis.Harness2

/-! Harness² 的 proposal 接受门接入通用 `GateAlgebra`：

`valid = true` 映射到 allow，`valid = false` 映射到 deny。这样
“非法 proposal 不进入 adopted harness” 就是框架的 deny 不执行定律。
Harness² 的递归/预算/selection 性质仍保留在 `ThirdPartyAnalysis/Harness2.lean`。
-/

namespace Harness2Framework

open Harness2

/-- validation 结果映射到 gate 的三值；Harness² 没有 ask 分支。 -/
inductive Acceptance where
  | allow
  | deny
  | ask
  deriving Repr, DecidableEq

def validityToAcceptance (valid : Bool) : Acceptance :=
  if valid then .allow else .deny

def acceptanceToCheck : Acceptance → Harness.Check
  | .allow => .allow
  | .deny => .deny
  | .ask => .ask

theorem valid_maps_allow : acceptanceToCheck (validityToAcceptance true) = .allow := rfl
theorem invalid_maps_deny : acceptanceToCheck (validityToAcceptance false) = .deny := rfl

/-- 用 validation 结果决定是否接受一个 proposal。 -/
def runAcceptance (valid : Bool) (broker : Option (Harness.BrokerDecision String))
    (input : String) : Harness.Execution String :=
  Harness.gateRun (acceptanceToCheck (validityToAcceptance valid)) broker input

theorem invalid_not_accepted (broker : Option (Harness.BrokerDecision String))
    (input : String) : (runAcceptance false broker input).executed = false := by
  simp [runAcceptance, validityToAcceptance, acceptanceToCheck, Harness.gateRun]

theorem valid_accepted (broker : Option (Harness.BrokerDecision String))
    (input : String) : (runAcceptance true broker input).executed = true := by
  simp [runAcceptance, validityToAcceptance, acceptanceToCheck, Harness.gateRun]

/-- proposal validation 接入 GateAlgebra。 -/
def gateAlgebra : Harness.GateAlgebra Acceptance
    (Harness.BrokerDecision String) String where
  deny := .deny
  ask := .ask
  brokerDeny := .deny
  modify := .modify
  run := fun a broker input => Harness.gateRun (acceptanceToCheck a) broker input
  deny_no_exec := by
    intro b i
    simp [acceptanceToCheck, Harness.gateRun]
  ask_none_no_exec := by
    intro i
    simp [acceptanceToCheck, Harness.gateRun]
  broker_deny_no_exec := by
    intro i
    simp [acceptanceToCheck, Harness.gateRun]
  modify_executes := by
    intro i j
    simp [acceptanceToCheck, Harness.gateRun]
  modify_input := by
    intro i j
    simp [acceptanceToCheck, Harness.gateRun]


/-! ## 完整 `System` 实例：Harness² 的递归控制循环 -/

open Classical
open Harness.Unified
open Harness.WorkflowSystem

/-- 一次 Harness² 递归运行的状态。`(mode, k)` 是 `WorkflowSystem` 的冻结定义。 -/
structure Harness2RunState where
  mode : Harness2.Mode := .parallel
  k : Nat := 1
  stageIndex : Nat := 0
  tree : List String := []
  candidate : Option Harness2.Proposal := none
  selection : Option Harness2.Label := none
  judged : Option (Option Nat) := none
  ledger : Harness2.Ledger := {}

inductive Harness2Cmd where
  | propose (p : Harness2.Proposal)
  | advance
  | select
  | judge (score : Option Nat)
  | nop

def Harness2RunState.stageLabelAt (s : Harness2RunState) : Harness2.Label :=
  (Harness2.stageLabels s.mode s.k).getD s.stageIndex (.inv 0)

def Harness2RunState.guard (s : Harness2RunState) (_ : Unit) : Harness2Cmd → Prop
  | .propose _ => s.stageIndex < Harness2.expectedSessions s.k
  | .advance =>
      s.stageIndex < Harness2.expectedSessions s.k ∧
        ∃ p, s.candidate = some p ∧ p.valid = true
  | .select => s.stageIndex = Harness2.expectedSessions s.k ∧ s.selection = none
  | .judge _ => s.selection ≠ none ∧ s.judged = none
  | .nop => False

def Harness2RunState.apply (s : Harness2RunState) : Harness2Cmd → Harness2RunState
  | .propose p => { s with candidate := some p }
  | .advance =>
      match s.candidate with
      | some p =>
          { s with
              stageIndex := s.stageIndex + 1
              tree := p.tree
              ledger :=
                { s.ledger with
                    sessions := s.stageLabelAt :: s.ledger.sessions } }
      | none => s
  | .select => { s with selection := (Harness2.poolLabels s.mode s.k).head? }
  | .judge score => { s with judged := some score }
  | .nop => s

noncomputable def step (s : Harness2RunState) (_ : Unit) (c : Harness2Cmd) :
    Option (Harness2RunState × Unit) :=
  if _h : s.guard () c then some (s.apply c, ()) else none

theorem step_guard (s : Harness2RunState) (κ : Unit) (c : Harness2Cmd)
    (s' : Harness2RunState) (κ' : Unit) (h : step s κ c = some (s', κ')) :
    s.guard κ c := by
  unfold step at h
  split at h
  · rename_i hg
    exact hg
  · simp at h

def cmdCode : Harness2Cmd → Nat
  | .propose _ => 1
  | .advance => 2
  | .select => 3
  | .judge _ => 4
  | .nop => 0

def commit (s : Harness2RunState) (_ : Harness2Cmd) : Harness2RunState := s

/-- 策略：propose → advance 共 3k 次，然后 select、judge。 -/
def Harness2RunState.policy (s : Harness2RunState) : Harness2Cmd :=
  if s.stageIndex < Harness2.expectedSessions s.k then
    match s.candidate with
    | none => .propose { tree := s.tree, valid := true }
    | some _ => .advance
  else if s.selection = none then .select
  else if s.judged = none then .judge none
  else .nop

def halt (s : Harness2RunState) (_ : Harness2Cmd) : Bool :=
  s.judged.isSome

noncomputable def harness2System : System Harness2RunState Harness2RunState Harness2Cmd Unit where
  view s := s
  policy := Harness2RunState.policy
  current _ := some ()
  guard := Harness2RunState.guard
  step := step
  commit := commit
  halt := halt
  step_guard := step_guard

theorem apply_plan (s : Harness2RunState) (c : Harness2Cmd) :
    (s.apply c).mode = s.mode ∧ (s.apply c).k = s.k := by
  cases c with
  | propose p => simp [Harness2RunState.apply]
  | advance =>
      cases hc : s.candidate <;> simp [Harness2RunState.apply, hc]
  | select => simp [Harness2RunState.apply]
  | judge score => simp [Harness2RunState.apply]
  | nop => simp [Harness2RunState.apply]

theorem step_plan (s : Harness2RunState) (κ : Unit) (c : Harness2Cmd)
    (s' : Harness2RunState) (κ' : Unit) (h : step s κ c = some (s', κ')) :
    s'.mode = s.mode ∧ s'.k = s.k := by
  unfold step at h
  split at h
  · simp at h
    cases h
    exact apply_plan s c
  · simp at h

theorem commit_plan (s : Harness2RunState) (c : Harness2Cmd) :
    (commit s c).mode = s.mode ∧ (commit s c).k = s.k := by
  simp [commit]

def waiting (s : Harness2RunState) : Prop :=
  s.stageIndex = Harness2.expectedSessions s.k ∧
    s.selection ≠ none ∧ s.judged = none

noncomputable def resume (s : Harness2RunState) (c : Harness2Cmd) :
    Option (Harness2RunState × Unit) :=
  match c with
  | .judge _ =>
      if waiting s then some (s.apply c, ()) else none
  | _ => none

theorem resume_waiting (s : Harness2RunState) (c : Harness2Cmd)
    (s' : Harness2RunState) (κ' : Unit) (h : resume s c = some (s', κ')) :
    waiting s := by
  cases c with
  | judge score =>
      simp only [resume] at h
      split at h
      · rename_i hw
        exact hw
      · simp at h
  | propose p => simp [resume] at h
  | advance => simp [resume] at h
  | select => simp [resume] at h
  | nop => simp [resume] at h

theorem resume_plan (s : Harness2RunState) (c : Harness2Cmd)
    (s' : Harness2RunState) (κ' : Unit) (h : resume s c = some (s', κ')) :
    s'.mode = s.mode ∧ s'.k = s.k := by
  cases c with
  | judge score =>
      simp only [resume] at h
      split at h
      · simp at h
        cases h
        exact apply_plan s (.judge score)
      · simp at h
  | propose p => simp [resume] at h
  | advance => simp [resume] at h
  | select => simp [resume] at h
  | nop => simp [resume] at h

/-- Harness² 的完整统一实例：递归计划冻结，judge 由外部 `resume` 恢复。 -/
noncomputable def harness2WorkflowSystem :
    WorkflowSystem (Harness2.Mode × Nat) Harness2RunState Harness2RunState
      Harness2Cmd Unit where
  definition s := (s.mode, s.k)
  system _ := harness2System
  waiting := waiting
  resume := resume
  step_definition := by
    intro s κ c s' κ' h
    obtain ⟨hm, hk⟩ := step_plan s κ c s' κ' h
    show (s'.mode, s'.k) = (s.mode, s.k)
    rw [hm, hk]
  commit_definition := by
    intro s c
    obtain ⟨hm, hk⟩ := commit_plan s c
    show ((commit s c).mode, (commit s c).k) = (s.mode, s.k)
    rw [hm, hk]
  resume_definition := by
    intro s c s' κ' h
    obtain ⟨hm, hk⟩ := resume_plan s c s' κ' h
    show (s'.mode, s'.k) = (s.mode, s.k)
    rw [hm, hk]
  resume_guard := by
    intro s c s' κ' h
    exact resume_waiting s c s' κ' h

theorem harness2_runWith_plan (cs : List Harness2Cmd) (s : Harness2RunState) :
    (harness2WorkflowSystem.runWith cs s).mode = s.mode ∧
      (harness2WorkflowSystem.runWith cs s).k = s.k := by
  have h := Harness.WorkflowSystem.runWith_definition harness2WorkflowSystem cs s
  simpa [harness2WorkflowSystem] using h

end Harness2Framework
