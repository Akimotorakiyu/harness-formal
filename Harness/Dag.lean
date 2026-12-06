import Harness.Orchestration

/-!
# DAG 的环检测与拓扑序

在 `Dag.ready` 之外补两层：

- `Path`：依赖边上的正向路径；
- `ranked` / `topo`：拓扑序证书。

定理：有拓扑序 ⇒ 无环；有环 ⇒ 不存在 ranking。
-/

namespace Harness.Dag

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

end Harness.Dag
