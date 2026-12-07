import Harness.Orchestration
import Harness.Dag

/-!
# LoopForge 的编排设计

对应 `Tencent/LoopForge` 的平台编排：

1. **LOOP 图**：Agent / Script / Human gate / Sub-LOOP 节点组成 DAG；保存时拒绝环。
   受控返工用 `rejectTo`，不是图边；human gate 节点用 `GateNode.await` 进入等待批准。
2. **条件路由**：Agent 或 Script 提交 route label 或 JSON artifact 条件；命中的边运行，
   未命中的边变 skipped；默认边只在没有条件命中时选。
3. **汇合**：`all_success` 只要有一条上游 skipped 就 skipped；
   `none_failed_min_one_success` 在至少一条选中边成功时继续。
   失败的上游边按 skipped 处理，使下游可以被跳过而不是永久 wait。
4. **返工 / 重跑**：`rejectTo` 把目标及其所有下游重置为 pending，目标 reworkCount+1，
   上游成功节点保留；`MaxReworks` 是返工预算。重跑允许从任意失败/取消/已成功节点重来。
5. **尝试围栏**：节点结果必须匹配当前 run generation；失败还必须是当前 attempt。
   旧 attempt 的产物（或显式 stale 标记）不进入下游输入。run generation 由
   `bumpGeneration` 推进；自动策略不自行 bump，需要 fence 时由外部命令发出。
6. **取消恢复**：从指定节点重跑时，被取消的并行分支及其下游一并恢复。
7. **Runner 租约**：claim 原子地挑选 queued 任务并写 lease owner/attempt；
   start/renew/complete 需要 owner；过期尝试回 queued，耗尽则 failed。
   租约作为 `LoopRunState.runner` 字段装配进统一 `System` 的命令与守卫。

这里只形式化结构不变量，不覆盖 MySQL 事务、Docker sandbox、真实 CLI 进程。
-/

namespace LoopForgeOrchestration

open Harness.Orchestration

/-! ## 1. LOOP 图与保存时校验 -/

inductive JoinRule where
  | allSuccess
  | noneFailedMinOneSuccess
  deriving Repr, DecidableEq

def JoinRule.isNoneFailed : JoinRule → Bool
  | .noneFailedMinOneSuccess => true
  | .allSuccess => false

@[simp] theorem isNoneFailed_true_iff (r : JoinRule) :
    r.isNoneFailed = true ↔ r = .noneFailedMinOneSuccess := by
  cases r <;> simp [JoinRule.isNoneFailed]

structure Node where
  id : Nat
  joinRule : JoinRule := .allSuccess
  defaultTarget : Option Nat := none
  /-- 该节点是 human gate：就绪后应进入 `waitingApproval` 而不是直接运行。 -/
  humanGate : Bool := false
  deriving Repr, DecidableEq

/-- `labels = none` 表示无条件边；`some ls` 表示 route 条件边。 -/
structure Edge where
  source : Nat
  target : Nat
  labels : Option (List Nat) := none
  deriving Repr, DecidableEq

structure Workflow where
  nodes : List Node
  edges : List Edge

/-- 把 LOOP 图投影到通用 `Dag`，复用 `Harness.Dag` 的路径与 ranking 定理。 -/
def Workflow.toDag (w : Workflow) : Dag :=
  { tasks := w.nodes.map Node.id
    deps := fun t => (w.edges.filter (fun e => e.target == t)).map Edge.source }

abbrev Reaches (w : Workflow) (a b : Nat) : Prop :=
  Harness.Dag.Path (w.toDag) a b

abbrev Ranked (w : Workflow) (r : Nat → Nat) : Prop :=
  Harness.Dag.ranked (w.toDag) r

/-- 保存时 `validateDAG` 的边闭合前提：每条边引用已知节点。 -/
def Workflow.WellFormed (w : Workflow) : Prop :=
  ∀ e ∈ w.edges,
    e.source ∈ w.nodes.map Node.id ∧ e.target ∈ w.nodes.map Node.id

theorem Reaches.trans {w : Workflow} {a b c : Nat}
    (p : Reaches w a b) (q : Reaches w b c) : Reaches w a c := by
  induction q generalizing a with
  | single h => exact Harness.Dag.Path.tail p h
  | tail q h ih => exact Harness.Dag.Path.tail (ih p) h

theorem toDag_edge_iff (w : Workflow) (a b : Nat) :
    Harness.Dag.edge (w.toDag) a b ↔
      ∃ e ∈ w.edges, e.source = a ∧ e.target = b := by
  unfold Harness.Dag.edge Workflow.toDag
  constructor
  · intro h
    rw [List.mem_map] at h
    obtain ⟨e, he, hsrc⟩ := h
    rw [List.mem_filter] at he
    exact ⟨e, he.1, hsrc, beq_iff_eq.mp he.2⟩
  · rintro ⟨e, he, hsrc, htgt⟩
    rw [List.mem_map]
    refine ⟨e, ?_, hsrc⟩
    rw [List.mem_filter]
    exact ⟨he, beq_iff_eq.mpr htgt⟩

/-- ranking 下路径严格递增，因此不能成环。 -/
theorem ranked_acyclic (w : Workflow) (r : Nat → Nat) (hr : Ranked w r) (t : Nat) :
    ¬ Reaches w t t :=
  Harness.Dag.ranked_acyclic hr t

/-- 严格祖先不可能同时是后代：否则形成环。 -/
theorem ancestor_not_descendant (w : Workflow) (r : Nat → Nat)
    (hr : Ranked w r) {a b : Nat} (h : Reaches w a b) : ¬ Reaches w b a := by
  intro hback
  have h1 := Harness.Dag.ranked_path_lt hr h
  have h2 := Harness.Dag.ranked_path_lt hr hback
  omega

/-- 有限、边闭合的无环 LOOP 图存在拓扑 ranking。
    这正是保存时 DAG 校验要保证的性质：环在保存阶段被拒绝。 -/
theorem acyclic_has_topoRank (w : Workflow) (hwf : w.WellFormed)
    (h : Harness.Dag.acyclicOn (w.toDag)) :
    ∃ r : Nat → Nat, Ranked w r := by
  obtain ⟨r, hr⟩ := Harness.Dag.acyclic_has_topoRank (w.toDag) h
  refine ⟨r, ?_⟩
  intro a b he
  obtain ⟨e, hee, hsa, htb⟩ := (toDag_edge_iff w a b).mp he
  have ha : a ∈ (w.toDag).tasks := by
    simpa [Workflow.toDag, hsa] using (hwf e hee).1
  have hb : b ∈ (w.toDag).tasks := by
    simpa [Workflow.toDag, htb] using (hwf e hee).2
  exact hr a b ha hb he

/-! ## 2. 条件路由与默认边 -/

def Edge.matches (e : Edge) (route : List Nat) : Bool :=
  match e.labels with
  | none => false
  | some labels => labels.any (fun l => route.contains l)

/-- 与引擎一致：条件边按命中决定；无条件边默认运行，
    但作为 `defaultTarget` 的边只在没有任何条件命中时运行。 -/
def Edge.chosen (defaultTarget : Option Nat) (anyMatch : Bool)
    (e : Edge) (route : List Nat) : Bool :=
  match e.labels with
  | some _ => e.matches route
  | none =>
      match defaultTarget with
      | some d => if e.target = d then !anyMatch else true
      | none => true

namespace Routing

def Outgoing (w : Workflow) (n : Nat) : List Edge :=
  w.edges.filter (fun e => e.source == n)

theorem conditional_chosen (e : Edge) (labels : List Nat) (route : List Nat)
    (defaultTarget : Option Nat) (anyMatch : Bool)
    (h : e.labels = some labels) :
    e.chosen defaultTarget anyMatch route =
      labels.any (fun l => route.contains l) := by
  simp [Edge.chosen, Edge.matches, h]

theorem conditional_chosen_true_iff (e : Edge) (labels : List Nat) (route : List Nat)
    (defaultTarget : Option Nat) (anyMatch : Bool)
    (h : e.labels = some labels) :
    e.chosen defaultTarget anyMatch route = true ↔
      ∃ l ∈ labels, route.contains l = true := by
  rw [conditional_chosen e labels route defaultTarget anyMatch h]
  exact List.any_eq_true

/-- 有条件命中时，默认边不被选中。 -/
theorem default_not_chosen_of_match (e : Edge) (d : Nat) (route : List Nat)
    (hl : e.labels = none) (ht : e.target = d) :
    e.chosen (some d) true route = false := by
  simp [Edge.chosen, hl, ht]

/-- 没有条件命中时，默认边被选中。 -/
theorem default_chosen_of_no_match (e : Edge) (d : Nat) (route : List Nat)
    (hl : e.labels = none) (ht : e.target = d) :
    e.chosen (some d) false route = true := by
  simp [Edge.chosen, hl, ht]

/-- 只要存在条件命中，就至少有一条边被选中。 -/
theorem selected_of_match (outgoing : List Edge) (defaultTarget : Option Nat)
    (route : List Nat)
    (h : outgoing.any (fun e => e.matches route) = true) :
    ∃ e ∈ outgoing,
      e.chosen defaultTarget (outgoing.any (fun x => x.matches route)) route = true := by
  obtain ⟨e, he, hm⟩ := List.any_eq_true.mp h
  refine ⟨e, he, ?_⟩
  cases hl : e.labels with
  | none => simp [Edge.matches, hl] at hm
  | some labels =>
      have hany : e.matches route = true := hm
      simp [Edge.chosen, hl, hany]

/-- 没有条件命中且存在默认边时，默认边被选中。 -/
theorem selected_default_of_no_match (outgoing : List Edge) (e : Edge)
    (d : Nat) (route : List Nat)
    (he : e ∈ outgoing) (hl : e.labels = none) (ht : e.target = d)
    (hno : outgoing.any (fun x => x.matches route) = false) :
    ∃ e' ∈ outgoing,
      e'.chosen (some d) (outgoing.any (fun x => x.matches route)) route = true := by
  refine ⟨e, he, ?_⟩
  simp [Edge.chosen, hl, ht, hno]

/-- 路由不会无路可走：有命中边，或有默认边。 -/
theorem routing_never_dead_ends (outgoing : List Edge)
    (defaultTarget : Option Nat) (route : List Nat)
    (h : outgoing.any (fun e => e.matches route) = true ∨
         ∃ e ∈ outgoing, e.labels = none ∧ defaultTarget = some e.target) :
    ∃ e ∈ outgoing,
      e.chosen defaultTarget (outgoing.any (fun x => x.matches route)) route = true := by
  rcases h with hmatch | ⟨e, he, hl, hd⟩
  · exact selected_of_match outgoing defaultTarget route hmatch
  · by_cases hany : outgoing.any (fun x => x.matches route) = true
    · exact selected_of_match outgoing defaultTarget route hany
    · have hany' : outgoing.any (fun x => x.matches route) = false := by
        cases h : outgoing.any (fun x => x.matches route) <;> simp_all
      refine ⟨e, he, ?_⟩
      rw [hd]
      simp [Edge.chosen, hl, hany']

end Routing

/-! ## 3. 汇合规则与节点就绪 -/

inductive StepStatus where
  | pending
  | running
  | waitingApproval
  | pendingInput
  | succeeded
  | failed
  | skipped
  | cancelled
  deriving Repr, DecidableEq

inductive Readiness where
  | ready
  | skip
  | wait
  deriving Repr, DecidableEq

inductive EdgeOutcome where
  | selected
  | skipped
  | unresolved
  deriving Repr, DecidableEq

def EdgeOutcome.isSelected : EdgeOutcome → Bool
  | .selected => true
  | _ => false

def EdgeOutcome.isSkipped : EdgeOutcome → Bool
  | .skipped => true
  | _ => false

def EdgeOutcome.isUnresolved : EdgeOutcome → Bool
  | .unresolved => true
  | _ => false

@[simp] theorem EdgeOutcome.isSelected_true_iff (o : EdgeOutcome) :
    o.isSelected = true ↔ o = .selected := by
  cases o <;> simp [EdgeOutcome.isSelected]

@[simp] theorem EdgeOutcome.isSkipped_true_iff (o : EdgeOutcome) :
    o.isSkipped = true ↔ o = .skipped := by
  cases o <;> simp [EdgeOutcome.isSkipped]

@[simp] theorem EdgeOutcome.isUnresolved_true_iff (o : EdgeOutcome) :
    o.isUnresolved = true ↔ o = .unresolved := by
  cases o <;> simp [EdgeOutcome.isUnresolved]

def edgeOutcome (status : Nat → StepStatus) (defaultTarget : Option Nat)
    (anyMatch : Bool) (e : Edge) (route : List Nat) : EdgeOutcome :=
  match status e.source with
  | .succeeded =>
      if e.chosen defaultTarget anyMatch route then .selected else .skipped
  | .skipped => .skipped
  | .failed => .skipped
  | _ => .unresolved

/-- 与 `nodeReadiness` 等价的三值结果：
    有空上游等待，全部完成则 ready，或按 join rule 跳过。 -/
def classify (outs : List EdgeOutcome) (rule : JoinRule) : Readiness :=
  if outs.isEmpty then .ready
  else if outs.any EdgeOutcome.isUnresolved then .wait
  else if rule.isNoneFailed && outs.any EdgeOutcome.isSelected then .ready
  else if outs.any EdgeOutcome.isSkipped then .skip
  else .ready

theorem classify_empty (rule : JoinRule) : classify [] rule = .ready := by
  simp [classify]

theorem classify_wait_of_unresolved (outs : List EdgeOutcome) (rule : JoinRule)
    (h : outs.any EdgeOutcome.isUnresolved = true) :
    classify outs rule = .wait := by
  unfold classify
  have hne : outs.isEmpty = false := by
    cases outs with
    | nil => simp at h
    | cons _ _ => rfl
  simp [hne, h]

/-- `none_failed_min_one_success`：至少一条选中边时继续。 -/
theorem classify_ready_of_noneFailed_selected (outs : List EdgeOutcome)
    (hno : outs.any EdgeOutcome.isUnresolved = false)
    (hsel : outs.any EdgeOutcome.isSelected = true) :
    classify outs .noneFailedMinOneSuccess = .ready := by
  unfold classify
  by_cases hem : outs.isEmpty = true
  · simp [hem]
  · simp [hem, hno, hsel]

/-- `all_success`：只要有一条上游 skipped，就跳过汇合节点。 -/
theorem classify_skip_of_allSuccess_skipped (outs : List EdgeOutcome)
    (hno : outs.any EdgeOutcome.isUnresolved = false)
    (hsk : outs.any EdgeOutcome.isSkipped = true) :
    classify outs .allSuccess = .skip := by
  unfold classify
  by_cases hem : outs.isEmpty = true
  · have hnil : outs = [] := by simpa using hem
    have := List.any_eq_true.mp hsk
    obtain ⟨x, hx, _⟩ := this
    rw [hnil] at hx
    simp at hx
  · simp [hem, hno, hsk]

/-- 没有 unresolved、没有 skipped：无论是哪种 join rule，节点都 ready。 -/
theorem classify_ready_of_no_skipped (outs : List EdgeOutcome) (rule : JoinRule)
    (hno : outs.any EdgeOutcome.isUnresolved = false)
    (hsk : outs.any EdgeOutcome.isSkipped = false) :
    classify outs rule = .ready := by
  unfold classify
  by_cases hem : outs.isEmpty = true
  · simp [hem]
  · cases rule with
    | allSuccess => simp [hem, hno, hsk, JoinRule.isNoneFailed]
    | noneFailedMinOneSuccess =>
        by_cases hsel : outs.any EdgeOutcome.isSelected = true
        · simp [hem, hno, hsel, JoinRule.isNoneFailed]
        · simp [hem, hno, hsel, hsk, JoinRule.isNoneFailed]

/-- skip 一定意味着至少有一条上游边 skipped。 -/
theorem classify_skip_has_skipped (outs : List EdgeOutcome) (rule : JoinRule)
    (h : classify outs rule = .skip) :
    outs.any EdgeOutcome.isSkipped = true := by
  unfold classify at h
  by_cases hem : outs.isEmpty = true
  · simp [hem] at h
  · by_cases hno : outs.any EdgeOutcome.isUnresolved = true
    · simp [hem, hno] at h
    · by_cases hready :
          (rule = .noneFailedMinOneSuccess ∧ EdgeOutcome.selected ∈ outs) = true
      · simp [hem, hno, hready] at h
      · by_cases hsk : outs.any EdgeOutcome.isSkipped = true
        · exact hsk
        · simp [hem, hno, hsk] at h

/-- 非空、无 unresolved、无 skipped 的边结果里一定有一条 selected。 -/
theorem has_selected_of_resolved_nonempty (outs : List EdgeOutcome)
    (hne : outs ≠ [])
    (hno : outs.any EdgeOutcome.isUnresolved = false)
    (hsk : outs.any EdgeOutcome.isSkipped = false) :
    outs.any EdgeOutcome.isSelected = true := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil outs hne
  have hnu : ¬ x.isUnresolved = true :=
    (List.any_eq_false.mp hno) x hx
  have hsk' : ¬ x.isSkipped = true :=
    (List.any_eq_false.mp hsk) x hx
  cases x with
  | selected => exact List.any_eq_true.mpr ⟨.selected, hx, rfl⟩
  | skipped => exact absurd rfl hsk'
  | unresolved => exact absurd rfl hnu

/-- 非空且已全部解决时，ready 的汇合点一定有至少一条选中边。
    这就是「下游只在某个上游成功后启动」的结构保证。 -/
theorem classify_ready_has_selected (outs : List EdgeOutcome) (rule : JoinRule)
    (h : classify outs rule = .ready) :
    outs = [] ∨ outs.any EdgeOutcome.isSelected = true := by
  by_cases hem : outs = []
  · exact Or.inl hem
  · right
    unfold classify at h
    by_cases hempty : outs.isEmpty = true
    · have : outs = [] := by simpa using hempty
      exact absurd this hem
    · by_cases hno : outs.any EdgeOutcome.isUnresolved = true
      · simp [hempty, hno] at h
      · have hnof : outs.any EdgeOutcome.isUnresolved = false := by
          cases h' : outs.any EdgeOutcome.isUnresolved <;> simp_all
        by_cases hsel : outs.any EdgeOutcome.isSelected = true
        · exact hsel
        · by_cases hskip : outs.any EdgeOutcome.isSkipped = true
          · simp [hempty, hnof, hsel, hskip] at h
          · have hskipf : outs.any EdgeOutcome.isSkipped = false := by
              cases h' : outs.any EdgeOutcome.isSkipped <;> simp_all
            exact has_selected_of_resolved_nonempty outs hem hnof hskipf

/-! ## 4. 返工：重置范围、上游保留与预算 -/

/-- `rejectTo` 的重置集合：目标、目标的全部下游，以及发起打回的节点。
    注意它不包含目标的严格祖先。 -/
def ResetSet (w : Workflow) (target rejector : Nat) (x : Nat) : Prop :=
  x = target ∨ Reaches w target x ∨ (x = rejector ∧ rejector ≠ target)

theorem target_mem_reset (w : Workflow) (target rejector : Nat) :
    ResetSet w target rejector target := Or.inl rfl

theorem descendant_mem_reset (w : Workflow) (target rejector x : Nat)
    (h : Reaches w target x) : ResetSet w target rejector x :=
  Or.inr (Or.inl h)

theorem rejector_mem_reset (w : Workflow) (target rejector : Nat)
    (h : rejector ≠ target) : ResetSet w target rejector rejector :=
  Or.inr (Or.inr ⟨rfl, h⟩)

/-- 目标及其下游对下游封闭；这正是「返工重跑整条后缀」的结构。 -/
theorem reset_closed_under_descendant (w : Workflow) (target rejector x y : Nat)
    (hx : x = target ∨ Reaches w target x) (hxy : Reaches w x y) :
    ResetSet w target rejector y := by
  rcases hx with rfl | htx
  · exact Or.inr (Or.inl hxy)
  · exact Or.inr (Or.inl (Reaches.trans htx hxy))

/-- 环不存在时，目标的严格祖先不在重置集合里：
    返工只重跑目标及其下游，已经成功的上游保留。 -/
theorem reset_preserves_strict_ancestor (w : Workflow) (r : Nat → Nat)
    (hr : Ranked w r) {target rejector x : Nat}
    (hx : Reaches w x target) (hxne : x ≠ target) (hxr : x ≠ rejector) :
    ¬ ResetSet w target rejector x := by
  intro h
  rcases h with htarget | hdesc | ⟨hrejector, _⟩
  · exact hxne htarget
  · have hcycle : Reaches w x x := Reaches.trans hx hdesc
    exact ranked_acyclic w r hr x hcycle
  · exact hxr hrejector

/-- 返工预算：`MaxReworks` 为 0 表示不限制；否则每次打回消耗一格。 -/
structure ReworkBudget where
  count : Nat
  max : Nat
  deriving Repr

def ReworkBudget.allows (b : ReworkBudget) : Bool :=
  b.max == 0 || b.count < b.max

def ReworkBudget.spend (b : ReworkBudget) : Option ReworkBudget :=
  if b.allows then
    some { b with count := b.count + 1 }
  else none

theorem spend_none_of_exhausted (b : ReworkBudget) (hmax : 0 < b.max)
    (hcount : b.max ≤ b.count) : b.spend = none := by
  have hnot : b.allows = false := by
    unfold ReworkBudget.allows
    have h1 : b.max ≠ 0 := by omega
    have h2 : ¬ b.count < b.max := by omega
    simp [h1, h2]
  simp [ReworkBudget.spend, hnot]

theorem spend_increments (b b' : ReworkBudget) (h : b.spend = some b') :
    b'.count = b.count + 1 := by
  unfold ReworkBudget.spend at h
  split at h
  · simp at h
    subst h
    rfl
  · simp at h

theorem spend_bounded (b b' : ReworkBudget) (hmax : 0 < b.max)
    (h : b.spend = some b') : b'.count ≤ b.max := by
  unfold ReworkBudget.spend at h
  split at h
  · rename_i hallows
    simp at h
    subst h
    unfold ReworkBudget.allows at hallows
    simp at hallows
    rcases hallows with h0 | hlt
    · omega
    · simp
      omega
  · simp at h

theorem spend_never_decreases (b b' : ReworkBudget) (h : b.spend = some b') :
    b.count ≤ b'.count := by
  have := spend_increments b b' h
  omega

/-! ## 5. 节点结果的 generation / attempt 围栏 -/

def StepStatus.inFlight : StepStatus → Bool
  | .running => true
  | .pendingInput => true
  | _ => false

@[simp] theorem inFlight_running : StepStatus.running.inFlight = true := rfl
@[simp] theorem inFlight_pendingInput : StepStatus.pendingInput.inFlight = true := rfl
@[simp] theorem inFlight_pending : StepStatus.pending.inFlight = false := rfl
@[simp] theorem inFlight_succeeded : StepStatus.succeeded.inFlight = false := rfl
@[simp] theorem inFlight_failed : StepStatus.failed.inFlight = false := rfl
@[simp] theorem inFlight_skipped : StepStatus.skipped.inFlight = false := rfl
@[simp] theorem inFlight_cancelled : StepStatus.cancelled.inFlight = false := rfl
@[simp] theorem inFlight_waiting : StepStatus.waitingApproval.inFlight = false := rfl

structure NodeOutcome where
  generation : Nat
  attempt : Nat
  success : Bool
  deriving Repr

/-- 与 `shouldCommitNodeOutcome` 一致：generation 必须匹配；
    节点必须仍在 running / pending_input；成功可以晚于 attempt 递增落地，
    失败则必须匹配当前 attempt。 -/
def shouldCommit (generation : Nat) (status : StepStatus) (attempt : Nat)
    (o : NodeOutcome) : Bool :=
  if o.generation = generation ∧ status.inFlight then
    if o.success then true else o.attempt = attempt
  else false

theorem stale_generation_rejected (generation attempt : Nat)
    (s : StepStatus) (o : NodeOutcome) (h : o.generation ≠ generation) :
    shouldCommit generation s attempt o = false := by
  simp [shouldCommit, h]

theorem not_in_flight_rejected (generation attempt : Nat) (s : StepStatus)
    (o : NodeOutcome) (h : s.inFlight = false) :
    shouldCommit generation s attempt o = false := by
  simp [shouldCommit, h]

theorem live_success_commits (generation : Nat) (s : StepStatus) (attempt : Nat)
    (o : NodeOutcome) (hg : o.generation = generation)
    (hs : s.inFlight = true) (hok : o.success = true) :
    shouldCommit generation s attempt o = true := by
  simp [shouldCommit, hg, hs, hok]

theorem live_current_failure_commits (generation : Nat) (s : StepStatus)
    (attempt : Nat) (o : NodeOutcome) (hg : o.generation = generation)
    (hs : s.inFlight = true) (hok : o.success = false)
    (ha : o.attempt = attempt) :
    shouldCommit generation s attempt o = true := by
  simp [shouldCommit, hg, hs, hok, ha]

theorem stale_failure_rejected (generation : Nat) (s : StepStatus)
    (attempt : Nat) (o : NodeOutcome) (hg : o.generation = generation)
    (hs : s.inFlight = true) (hok : o.success = false)
    (ha : o.attempt ≠ attempt) :
    shouldCommit generation s attempt o = false := by
  simp [shouldCommit, hg, hs, hok, ha]

/-- 成功结果可以晚于 attempt 递增落地，但失败结果不行。 -/
theorem success_ignores_attempt (generation : Nat) (s : StepStatus)
    (attempt : Nat) (o : NodeOutcome) (hg : o.generation = generation)
    (hs : s.inFlight = true) (hok : o.success = true) :
    shouldCommit generation s attempt o = true :=
  live_success_commits generation s attempt o hg hs hok

/-- 提交成功时 outcome 的 generation 必然等于当前 run generation。 -/
theorem shouldCommit_true_generation (generation : Nat) (status : StepStatus)
    (attempt : Nat) (o : NodeOutcome)
    (h : shouldCommit generation status attempt o = true) :
    o.generation = generation := by
  unfold shouldCommit at h
  split at h
  · rename_i hc
    exact hc.1
  · simp at h

/-- 提交成功时节点必须仍在执行中（`running` / `pendingInput`）。 -/
theorem shouldCommit_true_inFlight (generation : Nat) (status : StepStatus)
    (attempt : Nat) (o : NodeOutcome)
    (h : shouldCommit generation status attempt o = true) :
    status.inFlight = true := by
  unfold shouldCommit at h
  split at h
  · rename_i hc
    exact hc.2
  · simp at h

/-- 失败结果必须携带当前 attempt。 -/
theorem shouldCommit_true_failure_attempt (generation : Nat)
    (status : StepStatus) (attempt : Nat) (o : NodeOutcome)
    (hok : o.success = false)
    (h : shouldCommit generation status attempt o = true) :
    o.attempt = attempt := by
  unfold shouldCommit at h
  split at h
  · rename_i hc
    simp only [hok] at h
    exact of_decide_eq_true h
  · simp at h

structure Artifact where
  nodeId : Nat
  attempt : Nat
  stale : Bool := false

/-- 显式 stale 标记或非当前 attempt 的产物都不进入下游输入。 -/
def Artifact.isStale (a : Artifact) (currentAttempt : Nat) : Bool :=
  a.stale || a.attempt ≠ currentAttempt

theorem old_attempt_artifact_stale (a : Artifact) (current : Nat)
    (h : a.attempt ≠ current) : a.isStale current = true := by
  simp [Artifact.isStale, h]

theorem current_artifact_visible (a : Artifact) (current : Nat)
    (h : a.attempt = current) (hstale : a.stale = false) :
    a.isStale current = false := by
  simp [Artifact.isStale, h, hstale]

/-- 即使 attempt 匹配，显式 stale 标记仍使产物不可见。 -/
theorem stale_flag_stale (a : Artifact) (current : Nat)
    (h : a.stale = true) : a.isStale current = true := by
  simp [Artifact.isStale, h]

/-! ## 6. 从指定节点重跑：恢复被取消的并行分支 -/

/-- `Retry` 的重置集合：起点、起点下游、取消状态的节点，
    以及被取消节点的下游。已成功的无关兄弟分支不在其中。 -/
def RetryReset (w : Workflow) (start : Nat) (status : Nat → StepStatus)
    (x : Nat) : Prop :=
  x = start ∨ Reaches w start x ∨ status x = .cancelled ∨
    ∃ c, status c = .cancelled ∧ Reaches w c x

theorem retry_resets_start (w : Workflow) (start : Nat)
    (status : Nat → StepStatus) : RetryReset w start status start :=
  Or.inl rfl

theorem retry_resets_descendant (w : Workflow) (start : Nat)
    (status : Nat → StepStatus) {x : Nat} (h : Reaches w start x) :
    RetryReset w start status x :=
  Or.inr (Or.inl h)

theorem retry_revives_cancelled_sibling (w : Workflow) (start : Nat)
    (status : Nat → StepStatus) {x : Nat} (h : status x = .cancelled) :
    RetryReset w start status x :=
  Or.inr (Or.inr (Or.inl h))

theorem retry_revives_cancelled_descendant (w : Workflow) (start : Nat)
    (status : Nat → StepStatus) {c x : Nat}
    (hc : status c = .cancelled) (h : Reaches w c x) :
    RetryReset w start status x :=
  Or.inr (Or.inr (Or.inr ⟨c, hc, h⟩))

/-- 不在起点下游、也不是取消分支的已成功兄弟节点保持原状。 -/
theorem retry_keeps_succeeded_sibling (w : Workflow) (start : Nat)
    (status : Nat → StepStatus) {x : Nat}
    (hx : status x = .succeeded) (hne : x ≠ start)
    (hreach : ¬ Reaches w start x)
    (hcancel : ∀ c, status c = .cancelled → ¬ Reaches w c x) :
    ¬ RetryReset w start status x := by
  intro h
  rcases h with hstart | hdesc | hcancel | ⟨c, hc, hcx⟩
  · exact hne hstart
  · exact hreach hdesc
  · rw [hx] at hcancel
    simp at hcancel
  · exact hcancel c hc hcx

/-! ## 7. Runner 任务租约 -/

inductive RunnerTaskStatus where
  | queued
  | leased
  | running
  | succeeded
  | failed
  | canceled
  deriving Repr, DecidableEq

def RunnerTaskStatus.isQueued : RunnerTaskStatus → Bool
  | .queued => true
  | _ => false

def RunnerTaskStatus.isLive : RunnerTaskStatus → Bool
  | .leased => true
  | .running => true
  | _ => false

@[simp] theorem isQueued_true_iff (s : RunnerTaskStatus) :
    s.isQueued = true ↔ s = .queued := by
  cases s <;> simp [RunnerTaskStatus.isQueued]

@[simp] theorem isLive_true_iff (s : RunnerTaskStatus) :
    s.isLive = true ↔ s = .leased ∨ s = .running := by
  cases s <;> simp [RunnerTaskStatus.isLive]

structure RunnerTask where
  status : RunnerTaskStatus := .queued
  attempt : Nat := 0
  maxAttempts : Nat := 3
  owner : Option Nat := none
  leaseUntil : Nat := 0
  provider : Nat := 0
  allowedProviders : List Nat := []
  targetRunner : Option Nat := none
  deriving Repr

def RunnerTask.targets (t : RunnerTask) (r : Nat) : Bool :=
  match t.targetRunner with
  | none => true
  | some x => x = r

def RunnerTask.claimable (t : RunnerTask) (r : Nat) : Bool :=
  t.status.isQueued && t.allowedProviders.contains t.provider && t.targets r

/-- 原子 claim：只有 queued、provider 匹配、target 匹配的任务可被租用。 -/
def RunnerTask.claim (t : RunnerTask) (r now ttl : Nat) : Option RunnerTask :=
  if t.claimable r then
    some { t with
      status := .leased
      owner := some r
      attempt := t.attempt + 1
      leaseUntil := now + ttl }
  else none

theorem claim_requires_queued (t t' : RunnerTask) (r now ttl : Nat)
    (h : t.claim r now ttl = some t') : t.status = .queued := by
  unfold RunnerTask.claim at h
  by_cases hc : t.claimable r
  · unfold RunnerTask.claimable at hc
    simp at hc
    exact hc.1.1
  · simp [hc] at h

theorem claim_sets_owner (t t' : RunnerTask) (r now ttl : Nat)
    (h : t.claim r now ttl = some t') : t'.owner = some r := by
  unfold RunnerTask.claim at h
  split at h
  · simp at h
    subst h
    rfl
  · simp at h

theorem claim_sets_leased (t t' : RunnerTask) (r now ttl : Nat)
    (h : t.claim r now ttl = some t') : t'.status = .leased := by
  unfold RunnerTask.claim at h
  split at h
  · simp at h
    subst h
    rfl
  · simp at h

theorem claim_increments_attempt (t t' : RunnerTask) (r now ttl : Nat)
    (h : t.claim r now ttl = some t') : t'.attempt = t.attempt + 1 := by
  unfold RunnerTask.claim at h
  split at h
  · simp at h
    subst h
    rfl
  · simp at h

/-- claim 之后任务不再是 queued，因此不会再被另一个 runner 抢到。 -/
theorem claimed_not_reclaimable (t t' : RunnerTask) (r now ttl : Nat)
    (h : t.claim r now ttl = some t') (r2 : Nat) : t'.claimable r2 = false := by
  have hstatus := claim_sets_leased t t' r now ttl h
  unfold RunnerTask.claimable
  simp [hstatus]

def RunnerTask.ownedBy (t : RunnerTask) (r : Nat) : Bool :=
  (t.owner == some r) && t.status.isLive

/-- start 只接受当前 lease owner。 -/
def RunnerTask.start (t : RunnerTask) (r : Nat) : Option RunnerTask :=
  if t.ownedBy r then some { t with status := .running } else none

theorem start_wrong_owner (t : RunnerTask) (r r' : Nat)
    (hown : t.owner = some r') (hne : r' ≠ r) :
    t.start r = none := by
  have howner : (t.owner == some r) = false := by
    simp [hown, hne]
  simp [RunnerTask.start, RunnerTask.ownedBy, howner]

theorem start_requires_live (t : RunnerTask) (r : Nat)
    (h : t.status.isLive = false) : t.start r = none := by
  simp [RunnerTask.start, RunnerTask.ownedBy, h]

/-- 只有当前 lease owner 可以完成；完成后清空 owner 与租约。 -/
def RunnerTask.complete (t : RunnerTask) (r : Nat)
    (s : RunnerTaskStatus) : Option RunnerTask :=
  if t.ownedBy r ∧ (s = .succeeded ∨ s = .failed ∨ s = .canceled) then
    some { t with status := s, owner := none, leaseUntil := 0 }
  else none

theorem complete_wrong_owner (t : RunnerTask) (r r' : Nat)
    (hown : t.owner = some r') (hne : r' ≠ r) (s : RunnerTaskStatus) :
    t.complete r s = none := by
  have howner : (t.owner == some r) = false := by
    simp [hown, hne]
  simp [RunnerTask.complete, RunnerTask.ownedBy, howner]

theorem complete_clears_lease (t t' : RunnerTask) (r : Nat)
    (s : RunnerTaskStatus) (h : t.complete r s = some t') :
    t'.owner = none ∧ t'.leaseUntil = 0 := by
  unfold RunnerTask.complete at h
  split at h
  · simp at h
    subst h
    exact ⟨rfl, rfl⟩
  · simp at h

/-- 租约过期：未耗尽 maxAttempts 回 queued，耗尽则 failed；两种都清空 owner。 -/
def RunnerTask.expire (t : RunnerTask) : RunnerTask :=
  if t.status.isLive then
    { t with
        status := if t.attempt < t.maxAttempts then .queued else .failed
        owner := none
        leaseUntil := 0 }
  else t

theorem expire_requeues (t : RunnerTask) (hlive : t.status.isLive = true)
    (ha : t.attempt < t.maxAttempts) :
    (t.expire).status = .queued := by
  simp [RunnerTask.expire, hlive, ha]

theorem expire_fails (t : RunnerTask) (hlive : t.status.isLive = true)
    (ha : t.maxAttempts ≤ t.attempt) :
    (t.expire).status = .failed := by
  simp [RunnerTask.expire, hlive, Nat.not_lt.mpr ha]

theorem expire_clears_owner (t : RunnerTask) (hlive : t.status.isLive = true) :
    (t.expire).owner = none := by
  simp [RunnerTask.expire, hlive]

/-- 过期后旧 owner 不能再用旧租约完成任务。 -/
theorem expire_fences_old_owner (t : RunnerTask) (hlive : t.status.isLive = true)
    (r : Nat) (s : RunnerTaskStatus) :
    (t.expire).complete r s = none := by
  have howner : ((t.expire).owner == some r) = false := by
    simp [RunnerTask.expire, hlive]
  simp [RunnerTask.complete, RunnerTask.ownedBy, howner]

/-! ## 8. Human gate 的批准与打回 -/

structure GateNode where
  status : StepStatus := .pending
  route : Option Nat := none
  deriving Repr

/-- human gate 的就绪入口：pending 节点进入 waiting_approval。
    没有这个命令，`waitingApproval` 永远不可达。 -/
def GateNode.await (g : GateNode) : Option GateNode :=
  if g.status = .pending then
    some { g with status := .waitingApproval }
  else none

theorem await_requires_pending (g g' : GateNode)
    (h : g.await = some g') : g.status = .pending := by
  unfold GateNode.await at h
  split at h
  · assumption
  · simp at h

theorem await_sets_waiting (g g' : GateNode) (h : g.await = some g') :
    g'.status = .waitingApproval := by
  unfold GateNode.await at h
  split at h
  · simp at h
    subst h
    rfl
  · simp at h

/-- 人工批准只在 waiting_approval 时成立，并把节点标为 succeeded。 -/
def GateNode.approve (g : GateNode) : Option GateNode :=
  if g.status = .waitingApproval then
    some { g with status := .succeeded }
  else none

theorem approve_requires_waiting (g g' : GateNode)
    (h : g.approve = some g') : g.status = .waitingApproval := by
  unfold GateNode.approve at h
  split at h
  · assumption
  · simp at h

theorem approve_sets_succeeded (g g' : GateNode) (h : g.approve = some g') :
    g'.status = .succeeded := by
  unfold GateNode.approve at h
  split at h
  · simp at h
    subst h
    rfl
  · simp at h

theorem approved_once (g g' : GateNode) (h : g.approve = some g') :
    g'.approve = none := by
  have hs := approve_sets_succeeded g g' h
  simp [GateNode.approve, hs]

/-- 就绪后进入等待批准，并且等待状态确实可以接上批准。 -/
theorem await_then_approve (g g' : GateNode) (h : g.await = some g') :
    ∃ g'', g'.approve = some g'' ∧ g''.status = .succeeded := by
  refine ⟨{ g' with status := .succeeded }, ?_, rfl⟩
  have hw := await_sets_waiting g g' h
  simp [GateNode.approve, hw]

/-- 打回把节点重新置为 pending，并丢弃未生效的路由。 -/
def GateNode.rework (g : GateNode) : Option GateNode :=
  if g.status = .waitingApproval then
    some { g with status := .pending, route := none }
  else none

theorem rework_requires_waiting (g g' : GateNode)
    (h : g.rework = some g') : g.status = .waitingApproval := by
  unfold GateNode.rework at h
  split at h
  · assumption
  · simp at h

theorem rework_discards_route (g g' : GateNode) (h : g.rework = some g') :
    g'.route = none := by
  unfold GateNode.rework at h
  split at h
  · simp at h
    subst h
    rfl
  · simp at h

theorem rework_resets_pending (g g' : GateNode) (h : g.rework = some g') :
    g'.status = .pending := by
  unfold GateNode.rework at h
  split at h
  · simp at h
    subst h
    rfl
  · simp at h

end LoopForgeOrchestration
