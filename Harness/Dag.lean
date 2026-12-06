import Harness.Orchestration

/-!
# DAG 的环检测与拓扑序

在 `Dag.ready` 之外补两层：

- `Path`：依赖边上的正向路径；
- `ranked` / `topo`：拓扑序证书。

定理：有拓扑序 ⇒ 无环；有环 ⇒ 不存在 ranking。
-/

namespace Harness.Dag

open Classical
open Harness.Orchestration

/-- 依赖边：`a` 是 `b` 的依赖。 -/
def edge (d : Dag) (a b : TaskId) : Prop := a ∈ d.deps b

/-- 至少经过一条依赖边的路径。 -/
inductive Path (d : Dag) : TaskId → TaskId → Prop where
  | single {a b : TaskId} : edge d a b → Path d a b
  | tail {a b c : TaskId} : Path d a b → edge d b c → Path d a c

/-- 拓扑 ranking：依赖的 rank 严格更小。 -/
def ranked (d : Dag) (r : TaskId → Nat) : Prop :=
  ∀ a b, edge d a b → r a < r b

/-- ranking 沿路径严格递增。 -/
theorem ranked_path_lt {d : Dag} {r : TaskId → Nat} (hrank : ranked d r)
    {a b : TaskId} (p : Path d a b) : r a < r b := by
  induction p with
  | single h => exact hrank _ _ h
  | tail p h ih => exact Nat.lt_trans ih (hrank _ _ h)

/-- 有 ranking 的 DAG 无环。 -/
theorem ranked_acyclic {d : Dag} {r : TaskId → Nat} (hrank : ranked d r)
    (t : TaskId) : ¬ Path d t t := by
  intro p
  have h := ranked_path_lt hrank p
  exact Nat.lt_irrefl _ h

/-- 环：某个节点经过至少一条边回到自身。 -/
def hasCycle (d : Dag) : Prop := ∃ t, Path d t t

/-- 有环的 DAG 不存在 ranking。 -/
theorem cycle_no_rank {d : Dag} (hc : hasCycle d) : ¬ ∃ r, ranked d r := by
  rintro ⟨r, hr⟩
  obtain ⟨t, p⟩ := hc
  exact ranked_acyclic hr t p

/-- 拓扑序证书：`order` 是任务的排列，且每条依赖边从前往后。 -/
def topo (d : Dag) (order : List TaskId) : Prop :=
  order.Perm d.tasks ∧ ∀ a b, edge d a b → order.idxOf a < order.idxOf b

/-- 拓扑序给出 ranking。 -/
theorem topo_ranked {d : Dag} {order : List TaskId} (h : topo d order) :
    ranked d (fun t => order.idxOf t) :=
  h.2

/-- 有拓扑序的 DAG 无环。 -/
theorem topo_acyclic {d : Dag} {order : List TaskId} (h : topo d order) :
    ¬ hasCycle d := by
  rintro ⟨t, p⟩
  exact ranked_acyclic (topo_ranked h) t p


/-! ## 两个具体例子 -/

/-- 无环例子：`0 → 1 → 2`。 -/
def chain : Dag where
  tasks := [0, 1, 2]
  deps := fun t => if t = 1 then [0] else if t = 2 then [1] else []

/-- 有环例子：`0 ⇄ 1`。 -/
def cycle : Dag where
  tasks := [0, 1]
  deps := fun t => if t = 0 then [1] else if t = 1 then [0] else []

/-- 空 DAG 有拓扑序。 -/
def empty : Dag where
  tasks := []
  deps := fun _ => []

theorem empty_topo : topo empty [] := by
  simp [topo, empty, edge]

theorem cycle_hasCycle : hasCycle cycle := by
  have h1 : edge cycle 0 1 := by
    unfold edge cycle
    simp
  have h2 : edge cycle 1 0 := by
    unfold edge cycle
    simp
  exact ⟨0, Path.tail (Path.single h1) h2⟩

theorem cycle_no_ranking : ¬ ∃ r : TaskId → Nat, ranked cycle r :=
  cycle_no_rank cycle_hasCycle


/-! ## 有限无环 DAG 的拓扑 ranking 存在性 -/

/-- 过滤谓词逐点蕴含时，过滤结果是子表。 -/
theorem filter_sublist_of_imp {α : Type} {p q : α → Bool}
    (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter p).Sublist (l.filter q)
  | [] => .slnil
  | x :: xs => by
      have ih := filter_sublist_of_imp h xs
      by_cases hp : p x = true
      · have hq : q x = true := h x hp
        simp [List.filter, hp, hq]
        exact ih
      · by_cases hq : q x = true
        · simp [List.filter, hp, hq]
          exact .cons x ih
        · simp [List.filter, hp, hq]
          exact ih

/-- `t` 的（任务内）前驱集合。 -/
noncomputable def preds (d : Dag) (t : TaskId) : List TaskId :=
  d.tasks.filter (fun x => if _h : Path d x t then true else false)

theorem mem_preds {d : Dag} {x t : TaskId} :
    x ∈ preds d t ↔ x ∈ d.tasks ∧ Path d x t := by
  unfold preds
  rw [List.mem_filter]
  by_cases h : Path d x t <;> simp [h]

/-- 若 `a` 是 `b` 的依赖，前驱集合是子表。 -/
theorem preds_sublist_of_edge (d : Dag) {a b : TaskId} (h : edge d a b) :
    (preds d a).Sublist (preds d b) := by
  unfold preds
  apply filter_sublist_of_imp
  intro x hx
  by_cases hpa : Path d x a
  · have hpb : Path d x b := Path.tail hpa h
    simp [hpb]
  · simp [hpa] at hx

/-- `b` 的前驱里至少有 `a` 本身（只要 `a` 是任务）。 -/
theorem a_mem_preds_b (d : Dag) {a b : TaskId} (ha : a ∈ d.tasks)
    (h : edge d a b) : a ∈ preds d b := by
  rw [mem_preds]
  exact ⟨ha, Path.single h⟩

/-- 任务内无环：从任务出发没有回到自身的路径。 -/
def acyclicOn (d : Dag) : Prop :=
  ∀ t ∈ d.tasks, ¬ Path d t t

/-- 任务内无环时 `a` 不在自己的前驱集合里。 -/
theorem a_not_mem_preds_a (d : Dag) (hacyc : acyclicOn d) {a : TaskId}
    (ha : a ∈ d.tasks) : a ∉ preds d a := by
  intro hmem
  rw [mem_preds] at hmem
  exact hacyc a ha hmem.2

/-- 拓扑 ranking：任务内每条依赖边都严格增大 rank。 -/
def rankedOn (d : Dag) (r : TaskId → Nat) : Prop :=
  ∀ a b, a ∈ d.tasks → b ∈ d.tasks → edge d a b → r a < r b

/-- 真子表长度严格更小。 -/
theorem sublist_length_lt_of_ne {α : Type} {l1 l2 : List α}
    (h : l1.Sublist l2) (hne : l1 ≠ l2) : l1.length < l2.length := by
  apply Nat.lt_of_le_of_ne h.length_le
  intro heq
  exact hne (h.eq_of_length heq)

/-- 前驱集合大小就是一个拓扑 ranking。 -/
noncomputable def rank (d : Dag) (t : TaskId) : Nat :=
  (preds d t).length

/-- 有限任务图无环 ⇒ 有拓扑 ranking。 -/
theorem rankedOn_rank (d : Dag) (hacyc : acyclicOn d) :
    rankedOn d (rank d) := by
  intro a b ha hb h
  unfold rank
  have hs := preds_sublist_of_edge d h
  have hne : preds d a ≠ preds d b := by
    intro heq
    have hamem := a_mem_preds_b d ha h
    have hanot := a_not_mem_preds_a d hacyc ha
    have : a ∈ preds d a := by simpa [heq] using hamem
    exact hanot this
  exact sublist_length_lt_of_ne hs hne

/-- 拓扑序存在性：有限任务图内无环 ⇒ 存在拓扑 ranking。 -/
theorem acyclic_has_topoRank (d : Dag) (hacyc : acyclicOn d) :
    ∃ r : TaskId → Nat, rankedOn d r :=
  ⟨rank d, rankedOn_rank d hacyc⟩

/-- 按 ranking 排序任务，得到显式拓扑序。 -/
noncomputable def topoOrder (d : Dag) (r : TaskId → Nat) : List TaskId :=
  d.tasks.mergeSort (fun a b => decide (r a ≤ r b))


theorem topoOrder_perm (d : Dag) (r : TaskId → Nat) :
    (topoOrder d r).Perm d.tasks := by
  unfold topoOrder
  exact List.mergeSort_perm d.tasks _


theorem topoOrder_length (d : Dag) (r : TaskId → Nat) :
    (topoOrder d r).length = d.tasks.length :=
  (topoOrder_perm d r).length_eq


theorem topoOrder_nodup (d : Dag) (r : TaskId → Nat)
    (h : d.tasks.Nodup) : (topoOrder d r).Nodup :=
  (topoOrder_perm d r).symm.nodup h


theorem mem_topoOrder (d : Dag) (r : TaskId → Nat) (t : TaskId) :
    t ∈ topoOrder d r ↔ t ∈ d.tasks :=
  (topoOrder_perm d r).mem_iff

theorem topo_topoOrder (d : Dag) (r : TaskId → Nat) (hrank : rankedOn d r)
    (hclosed : ∀ a b, edge d a b → a ∈ d.tasks ∧ b ∈ d.tasks) :
    topo d (topoOrder d r) := by
  let le : TaskId → TaskId → Bool := fun a b => decide (r a ≤ r b)
  have hperm : (topoOrder d r).Perm d.tasks := by
    unfold topoOrder
    exact List.mergeSort_perm d.tasks le
  have hsorted : List.Pairwise (fun a b => r a ≤ r b) (topoOrder d r) := by
    unfold topoOrder
    have h := List.pairwise_mergeSort (le := le)
      (by
        intro a b c hab hbc
        simp [le] at hab hbc ⊢
        omega)
      (by
        intro a b
        by_cases h : r a ≤ r b
        · simp [le, h]
        · have h' : r b ≤ r a := by omega
          simp [le, h, h'])
      d.tasks
    simpa [le] using h
  constructor
  · exact hperm
  · intro a b he
    have hmem := hclosed a b he
    have hlt : r a < r b := hrank a b hmem.1 hmem.2 he
    have hai : a ∈ topoOrder d r := (hperm.mem_iff).mpr hmem.1
    have hbi : b ∈ topoOrder d r := (hperm.mem_iff).mpr hmem.2
    have hia : List.idxOf a (topoOrder d r) < (topoOrder d r).length :=
      List.idxOf_lt_length_iff.mpr hai
    have hib : List.idxOf b (topoOrder d r) < (topoOrder d r).length :=
      List.idxOf_lt_length_iff.mpr hbi
    have hgeta : (topoOrder d r)[List.idxOf a (topoOrder d r)] = a :=
      List.getElem_idxOf hia
    have hgetb : (topoOrder d r)[List.idxOf b (topoOrder d r)] = b :=
      List.getElem_idxOf hib
    by_cases hltidx : List.idxOf a (topoOrder d r) < List.idxOf b (topoOrder d r)
    · exact hltidx
    · exfalso
      have hle : List.idxOf b (topoOrder d r) ≤ List.idxOf a (topoOrder d r) := by
        omega
      rcases Nat.lt_or_eq_of_le hle with hltidx | heqidx
      · have hs := (List.pairwise_iff_getElem.mp hsorted)
            (List.idxOf b (topoOrder d r)) (List.idxOf a (topoOrder d r)) hib hia hltidx
        rw [hgetb, hgeta] at hs
        omega
      · have hba : b = a := by
          calc b = (topoOrder d r)[List.idxOf b (topoOrder d r)] := hgetb.symm
            _ = (topoOrder d r)[List.idxOf a (topoOrder d r)] := by simp [heqidx]
            _ = a := hgeta
        subst hba
        omega


/-- 有限任务图内无环且依赖边闭合时，存在显式拓扑列表。 -/
theorem acyclic_has_topoOrder (d : Dag)
    (hclosed : ∀ a b, edge d a b → a ∈ d.tasks ∧ b ∈ d.tasks)
    (hacyc : acyclicOn d) :
    ∃ order : List TaskId, topo d order := by
  refine ⟨topoOrder d (rank d), ?_⟩
  exact topo_topoOrder d (rank d) (rankedOn_rank d hacyc) hclosed

end Harness.Dag

