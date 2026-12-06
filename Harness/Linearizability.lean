import Harness.Calculus

/-!
# 线性化：历史、顺序链、可线性化

抽象模型：

- `Op` 有前置状态和后置状态；
- `Chain` 表示按某个顺序执行这些操作；
- `linearizable` 表示存在一个排列，使历史成为一条合法链。

不建模真实历史记录、返回值、实时顺序约束。
-/

namespace Harness.Linearizability

structure Op (S : Type) where
  pre : S
  post : S

inductive Chain {S : Type} : List (Op S) → S → S → Prop where
  | nil (s : S) : Chain [] s s
  | cons (op : Op S) (rest : List (Op S)) (s0 s1 s2 : S) :
      op.pre = s0 → op.post = s1 →
      Chain rest s1 s2 →
      Chain (op :: rest) s0 s2

/-- 历史 `hist` 可以重排成一条从 `s0` 到 `s1` 的合法链。 -/
def linearizable {S : Type} (hist : List (Op S)) (s0 s1 : S) : Prop :=
  ∃ order, order.Perm hist ∧ Chain order s0 s1

theorem linearizable_nil (s : S) : linearizable [] s s := by
  exact ⟨[], List.Perm.refl _, Chain.nil s⟩

theorem linearizable_singleton (op : Op S) (s0 s1 : S)
    (hpre : op.pre = s0) (hpost : op.post = s1) :
    linearizable [op] s0 s1 := by
  refine ⟨[op], List.Perm.refl _, ?_⟩
  exact Chain.cons op [] s0 s1 s1 hpre hpost (Chain.nil s1)

theorem chain_to_linearizable (order : List (Op S)) (h : Chain order s0 s1) :
    linearizable order s0 s1 :=
  ⟨order, List.Perm.refl order, h⟩


theorem Chain.append {xs ys : List (Op S)} {s0 s1 s2 : S}
    (h1 : Chain xs s0 s1) (h2 : Chain ys s1 s2) :
    Chain (xs ++ ys) s0 s2 := by
  induction h1 with
  | nil s => simpa using h2
  | cons op rest a b c hpre hpost hrest ih =>
      exact Chain.cons op (rest ++ ys) a b s2 hpre hpost (ih h2)

theorem linearizable_append {h1 h2 : List (Op S)} {s0 s1 s2 : S}
    (l1 : linearizable h1 s0 s1) (l2 : linearizable h2 s1 s2) :
    linearizable (h1 ++ h2) s0 s2 := by
  obtain ⟨o1, hp1, hc1⟩ := l1
  obtain ⟨o2, hp2, hc2⟩ := l2
  exact ⟨o1 ++ o2, hp1.append hp2, Chain.append hc1 hc2⟩


theorem linearizable_perm {h1 h2 : List (Op S)} {s0 s1 : S}
    (hp : h1.Perm h2) (l : linearizable h1 s0 s1) :
    linearizable h2 s0 s1 := by
  obtain ⟨order, hperm, hchain⟩ := l
  exact ⟨order, hperm.trans hp, hchain⟩

end Harness.Linearizability
