import Harness.Resource

/-!
# Wait-for graph：有序获取无环

多资源死锁的本质是 wait-for graph 出现环。
本文件给出通用刻画：

- `edge`：agent 等待另一个 agent 持有的资源（抽象边）；
- `rank`：资源/agent 的获取顺序；
- `ranked`：每条等待边严格增大 rank；
- `Path`：至少一条边的等待路径。

定理：ranked wait-for graph 无环；因此不存在两方/多方死锁环。
-/

namespace Harness.WaitGraph

inductive Path (edge : Nat → Nat → Prop) : Nat → Nat → Prop where
  | single {a b : Nat} : edge a b → Path edge a b
  | tail {a b c : Nat} : Path edge a b → edge b c → Path edge a c

def ranked (edge : Nat → Nat → Prop) (rank : Nat → Nat) : Prop :=
  ∀ a b, edge a b → rank a < rank b

theorem ranked_path_lt {edge : Nat → Nat → Prop} {rank : Nat → Nat}
    (h : ranked edge rank) {a b : Nat} (p : Path edge a b) : rank a < rank b := by
  induction p with
  | single hstep => exact h _ _ hstep
  | tail p hstep ih => exact Nat.lt_trans ih (h _ _ hstep)

def hasCycle (edge : Nat → Nat → Prop) : Prop :=
  ∃ a, Path edge a a

theorem ranked_no_cycle {edge : Nat → Nat → Prop} {rank : Nat → Nat}
    (h : ranked edge rank) : ¬ hasCycle edge := by
  rintro ⟨a, p⟩
  exact Nat.lt_irrefl _ (ranked_path_lt h p)

/-- 两条反向边不可能同时存在。 -/
theorem no_two_way_edge {edge : Nat → Nat → Prop} {rank : Nat → Nat}
    (h : ranked edge rank) (a b : Nat) : ¬ (edge a b ∧ edge b a) := by
  rintro ⟨hab, hba⟩
  have h1 := h a b hab
  have h2 := h b a hba
  omega

end Harness.WaitGraph
