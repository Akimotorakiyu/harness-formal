import Harness.Unified

/-!
# Harness² 的设计思想：一个可机器检查的形式化

对象：[google-research/harness2](https://github.com/google-research/harness2)
（v0.1.0，commit `6868817`）。

Harness² 是 **递归 harness 优化**：模型权重固定，围绕模型的 c1..c8 harness
（system prompt、guardrails、memory、tool guidance、subagents、skills、scripts、
plugins）被反复编辑。它有两层递归：

- **task-level**：Propose–Probe–Compose，对同一个 task 提出候选 harness，执行 probe，
  再根据行为对比 compose；
- **harnessing-level**：把 adopted harness 与有证据支持的 lesson 写入持久
  improvement harness，供后续 task 使用。

本文件形式化四组主张：

1. **预算恒等式**：parallel / sequential 两种模式都是 `R = 4k` rollouts、
   `P = 3k` improvement stages；base executions 计入 R。
2. **编辑面与接受**：proposal 只能在 editable surface 内；非法 proposal 重试一次，
   仍非法则回退到 fallback；接受的结果一定通过 validation。
3. **selection pool**：parallel 的 pool 恰好是 `agg1..aggk`，sequential 的 pool 恰好是
   `c1..ck`；base/reference executions 不在 pool 中。
4. **测量分离**：selection 先提交 chosen run，judge 之后才读取它；judge 失败是
   `none` 而不是 0，不进入分母。experience 只有 cue/lesson/evidence 都非空才入库；
   库按 domain 隔离。

不形式化：Python/uv 运行时、OpenCode/Codex executor、benchmark adapter、真实 LLM
proposal 质量、judge 模型、Docker/Pandoc 等外部工具。这里证明的是方法与数据边界。
-/

namespace Harness2

/-! ## 1. 预算恒等式与调度标签 -/

/-- 四种 final/候选标签；`base` 是共享参考执行。 -/
inductive Label where
  | base (n : Nat)
  | inv (n : Nat)
  | dom (n : Nat)
  | agg (n : Nat)
  | comp (n : Nat)
  deriving Repr, DecidableEq

inductive Mode where
  | parallel
  | sequential
  deriving Repr, DecidableEq

def expectedRollouts (k : Nat) : Nat := 4 * k

def expectedSessions (k : Nat) : Nat := 3 * k

/-- parallel：k 个 INV、k 个 DOM、k 个 AGG composition。 -/
def parallelStages (k : Nat) : List Label :=
  (List.range k).map (fun i => .inv (i + 1)) ++
  (List.range k).map (fun i => .dom (i + 1)) ++
  (List.range k).map (fun i => .agg (i + 1))

/-- sequential：每轮 INV、DOM、COMPOSE，共 k 轮。 -/
def sequentialStages : Nat → List Label
  | 0 => []
  | n + 1 => sequentialStages n ++ [.inv (n + 1), .dom (n + 1), .comp (n + 1)]

def stageLabels : Mode → Nat → List Label
  | .parallel, k => parallelStages k
  | .sequential, k => sequentialStages k

def rolloutLabels : Mode → Nat → List Label
  | .parallel, k => (List.range k).map (fun i => .base (i + 1)) ++ parallelStages k
  | .sequential, k => (List.range k).map (fun i => .base (i + 1)) ++ sequentialStages k

theorem parallelStages_length (k : Nat) :
    (parallelStages k).length = 3 * k := by
  simp [parallelStages, List.length_append, List.length_map, List.length_range]
  omega

theorem sequentialStages_length (k : Nat) :
    (sequentialStages k).length = 3 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp [sequentialStages, ih]
      omega

theorem stageLabels_length (mode : Mode) (k : Nat) :
    (stageLabels mode k).length = expectedSessions k := by
  cases mode with
  | parallel => simpa [stageLabels, expectedSessions] using parallelStages_length k
  | sequential => simpa [stageLabels, expectedSessions] using sequentialStages_length k

theorem rolloutLabels_length (mode : Mode) (k : Nat) :
    (rolloutLabels mode k).length = expectedRollouts k := by
  cases mode with
  | parallel =>
      simp [rolloutLabels, expectedRollouts, List.length_append, List.length_map,
        List.length_range, parallelStages_length]
      omega
  | sequential =>
      simp [rolloutLabels, expectedRollouts, List.length_append, List.length_map,
        List.length_range, sequentialStages_length]
      omega

/-- Ledger 的预算恒等式：R=4k、P=3k，且标签无重复。 -/
structure Ledger where
  rollouts : List Label := []
  sessions : List Label := []

def Ledger.R (l : Ledger) : Nat := l.rollouts.length

def Ledger.P (l : Ledger) : Nat := l.sessions.length

def Ledger.wf (l : Ledger) (k : Nat) : Prop :=
  l.rollouts.Nodup ∧ l.sessions.Nodup ∧
    l.R = expectedRollouts k ∧ l.P = expectedSessions k

theorem wf_counts (l : Ledger) (k : Nat) (h : l.wf k) :
    l.R = 4 * k ∧ l.P = 3 * k := by
  rcases h with ⟨_, _, hR, hP⟩
  exact ⟨hR, hP⟩

theorem wf_nodup (l : Ledger) (k : Nat) (h : l.wf k) :
    l.rollouts.Nodup ∧ l.sessions.Nodup := by
  rcases h with ⟨hr, hs, _, _⟩
  exact ⟨hr, hs⟩

/-- 两种模式生成的标签数量都满足预算恒等式。 -/
theorem schedule_counts (mode : Mode) (k : Nat) :
    (rolloutLabels mode k).length = 4 * k ∧
      (stageLabels mode k).length = 3 * k := by
  constructor
  · simpa [expectedRollouts] using rolloutLabels_length mode k
  · simpa [expectedSessions] using stageLabels_length mode k

/-! ## 2. editable surface 与 proposal 接受 -/

/-- 抽象 editable surface：允许的路径 + 保留脚本。 -/
structure Surface where
  allowed : List String
  reserved : List String

def Surface.editable (s : Surface) (rel : String) : Bool :=
  decide (rel ∈ s.allowed ∧ rel ∉ s.reserved)

/-- 读入时只保留 editable surface 内的文件；越界路径被拒绝。 -/
def Surface.read (s : Surface) (files : List String) : List String :=
  files.filter (fun rel => s.editable rel)

theorem read_mem (s : Surface) (files : List String) (rel : String)
    (h : rel ∈ s.read files) : rel ∈ files ∧ s.editable rel = true := by
  unfold Surface.read at h
  rw [List.mem_filter] at h
  exact h

theorem offsurface_not_read (s : Surface) (files : List String) (rel : String)
    (h : rel ∉ s.allowed) : rel ∉ s.read files := by
  intro hr
  have he := (read_mem s files rel hr).2
  simp [Surface.editable, h] at he

theorem reserved_not_read (s : Surface) (files : List String) (rel : String)
    (h : rel ∈ s.reserved) : rel ∉ s.read files := by
  intro hr
  have he := (read_mem s files rel hr).2
  simp [Surface.editable, h] at he

/-- 一次 proposal：harness 树（抽象成路径集合）与是否通过 validation。 -/
structure Proposal where
  tree : List String
  valid : Bool

inductive StageResult where
  | accepted (tree : List String)
  | fellBack (tree : List String)

def tryProposal (p : Option Proposal) : Option (List String) :=
  match p with
  | some q => if q.valid then some q.tree else none
  | none => none

/-- 最多两次 proposal；两次都非法则回退到 fallback。 -/
def improveStage (fallback : List String) (propose : Nat → Option Proposal) : StageResult :=
  match tryProposal (propose 1) with
  | some t => .accepted t
  | none =>
      match tryProposal (propose 2) with
      | some t => .accepted t
      | none => .fellBack fallback

theorem tryProposal_valid {p : Option Proposal} {t : List String}
    (h : tryProposal p = some t) :
    ∃ q, p = some q ∧ q.valid = true ∧ q.tree = t := by
  unfold tryProposal at h
  cases p with
  | none => simp at h
  | some q =>
      by_cases hv : q.valid
      · simp [hv] at h
        exact ⟨q, rfl, hv, h⟩
      · simp [hv] at h

theorem improveStage_accepted {fallback : List String} {propose : Nat → Option Proposal}
    {t : List String} (h : improveStage fallback propose = .accepted t) :
    (∃ q, propose 1 = some q ∧ q.valid = true ∧ q.tree = t) ∨
      (∃ q, propose 2 = some q ∧ q.valid = true ∧ q.tree = t) := by
  unfold improveStage at h
  split at h
  · rename_i p hp
    left
    have hpv := tryProposal_valid hp
    injection h with hEq
    subst t
    exact hpv
  · split at h
    · rename_i p hp
      right
      have hpv := tryProposal_valid hp
      injection h with hEq
      subst t
      exact hpv
    · simp at h

theorem improveStage_fellBack {fallback : List String} {propose : Nat → Option Proposal}
    {t : List String} (h : improveStage fallback propose = .fellBack t) :
    t = fallback := by
  unfold improveStage at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · simp at h
      exact h.symm

/-! ## 3. selection pool -/

/-- selection pool 恰好是当前模式的 k 个 final。 -/
def poolLabels : Mode → Nat → List Label
  | .parallel, k => (List.range k).map (fun i => .agg (i + 1))
  | .sequential, k => (List.range k).map (fun i => .comp (i + 1))

def chooseFromPool (pool : List Label) : Option Label :=
  match pool with
  | [] => none
  | l :: _ => some l

theorem poolLabels_length (mode : Mode) (k : Nat) :
    (poolLabels mode k).length = k := by
  cases mode <;> simp [poolLabels, List.length_map, List.length_range]

theorem base_not_in_pool (mode : Mode) (k n : Nat) :
    Label.base n ∉ poolLabels mode k := by
  cases mode <;> simp [poolLabels]

theorem chosen_mem_pool {pool : List Label} {l : Label}
    (h : chooseFromPool pool = some l) : l ∈ pool := by
  cases pool with
  | nil => simp [chooseFromPool] at h
  | cons x xs =>
      simp [chooseFromPool] at h
      subst l
      simp

theorem base_not_chosen (mode : Mode) (k n : Nat) :
    chooseFromPool (poolLabels mode k) ≠ some (Label.base n) := by
  intro h
  exact base_not_in_pool mode k n (chosen_mem_pool h)

/-! ## 4. domain library -/

structure Experience where
  cue : String
  lesson : String
  evidence : String

def Experience.valid (e : Experience) : Bool :=
  decide (e.cue ≠ "") && decide (e.lesson ≠ "") && decide (e.evidence ≠ "")

structure Library where
  domain : String
  entries : List (String × Experience) := []

/-- 只有同一 domain 且 experience 三个字段都非空时才入库。 -/
def Library.add (l : Library) (domain : String) (task : String) (e : Experience) :
    Option Library :=
  if domain = l.domain ∧ e.valid = true then
    some { l with entries := (task, e) :: l.entries }
  else none

theorem add_same_domain_valid (l : Library) (task : String) (e : Experience)
    (h : e.valid = true) :
    l.add l.domain task e =
      some { l with entries := (task, e) :: l.entries } := by
  simp [Library.add, h]

theorem add_other_domain_none (l : Library) (domain : String) (task : String)
    (e : Experience) (h : domain ≠ l.domain) : l.add domain task e = none := by
  simp [Library.add, h]

theorem add_invalid_none (l : Library) (task : String) (e : Experience)
    (h : e.valid = false) : l.add l.domain task e = none := by
  simp [Library.add, h]

/-! ## 5. judge 在 selection 之后，失败不是 0 -/

/-- selection 记录：成功才允许 judge。 -/
structure Selection where
  ok : Bool
  chosen : Option Label

/-- judge 只在 selection 成功后读取分数；selection 失败返回 none。 -/
def judge (sel : Selection) (score : Option Nat) : Option Nat :=
  if sel.ok then score else none

theorem judge_selection_failed (sel : Selection) (score : Option Nat)
    (h : sel.ok = false) : judge sel score = none := by
  simp [judge, h]

theorem judge_failed_not_zero (sel : Selection) :
    judge sel none = none := by
  cases sel.ok <;> simp [judge]

/-- 有分子和正分母才算 graded；否则 fraction 为 none。 -/
structure Scored where
  passed : Option Nat
  criteria : Option Nat

def Scored.graded (s : Scored) : Bool :=
  s.passed.isSome && s.criteria.isSome && (s.criteria.getD 0 > 0)

def Scored.frac (s : Scored) : Option Nat :=
  if s.graded then s.passed else none

theorem ungraded_frac_none (s : Scored) (h : s.graded = false) : s.frac = none := by
  simp [Scored.frac, h]

theorem judge_failure_ungraded (s : Scored) (h : s.passed = none) :
    s.graded = false := by
  simp [Scored.graded, h]

end Harness2
