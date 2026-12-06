/-!
# 通用 Agent Harness 框架

我们把调研过的五种 harness 抽象成六个正交组件：

1. **Lens**：状态 `S` 与模型可见上下文 `C` 之间的 get/put，满足 lens 律。
2. **Machine**：`(S, C, A)` 上的反馈回路 `adopt → view → policy → step → halt`。
3. **MonotoneStep**：每步只增加轮次/成本，给出 fuel 上界与成本单调性。
4. **LogAlgebra**：事件日志到模型历史的纯投影，含不可见事件、见证律与压缩投影。
5. **RegistryAlgebra**：可逆插件注册，挂载/卸载、clean 状态与 LIFO 还原。
6. **GateAlgebra**：同步策略 + 异步 broker 的执行门控，fail-closed。
7. **PlanAlgebra**：模式格上的单调收紧，plan 绝不比原模式宽。

具体 harness 的独立证明在 `ThirdPartyAnalysis/`（第三方分析），通过 `Harness/Adapters/` 接入本文件。
-/

namespace Harness

/-! ## 1. Lens：上下文的所有权 -/

structure Lens (S C : Type) where
  get : S → C
  put : S → C → S
  get_put : ∀ s c, get (put s c) = c
  put_get : ∀ s, put s (get s) = s

/-- 写回后的上下文正是写入的值。 -/
theorem Lens.get_put' (l : Lens S C) (s : S) (c : C) : l.get (l.put s c) = c :=
  l.get_put s c

/-- 把读到的值原样写回不改变状态。 -/
theorem Lens.put_get' (l : Lens S C) (s : S) : l.put s (l.get s) = s :=
  l.put_get s

/-! ## 2. Machine：反馈回路与 fuel -/

structure Machine (S C A : Type) where
  view : S → C
  adopt : S → S
  policy : C → A
  step : S → A → S
  halt : S → A → Bool

/-- 一步：先采纳外部状态，再投影、决策、执行。 -/
def Machine.tick (m : Machine S C A) (s : S) : S × A :=
  let s := m.adopt s
  let a := m.policy (m.view s)
  (m.step s a, a)

/-- fuel 驱动的回路。 `halt` 为真时停止。 -/
def Machine.run (m : Machine S C A) : Nat → S → S
  | 0, s => s
  | n + 1, s =>
      let p := m.tick s
      if m.halt p.1 p.2 then p.1 else m.run n p.1

@[simp] theorem Machine.run_zero (m : Machine S C A) (s : S) : m.run 0 s = s := rfl

theorem Machine.run_succ (m : Machine S C A) (n : Nat) (s : S) :
    m.run (n + 1) s =
      (if m.halt (m.tick s).1 (m.tick s).2 then (m.tick s).1 else m.run n (m.tick s).1) := rfl

/-- 一步 halt 后不再继续。 -/
theorem Machine.run_halted (m : Machine S C A) (_n : Nat) (s : S)
    (h : m.halt (m.tick s).1 (m.tick s).2 = true) :
    m.run (n + 1) s = (m.tick s).1 := by
  simp [Machine.run, h]

/-! ## 3. MonotoneStep：轮次/成本单调与 fuel 界 -/

structure MonotoneStep (S A : Type) where
  step : S → A → S
  turn : S → Nat
  cost : S → Nat
  turn_mono : ∀ s a, turn s ≤ turn (step s a)
  turn_le : ∀ s a, turn (step s a) ≤ turn s + 1
  cost_mono : ∀ s a, cost s ≤ cost (step s a)

def MonotoneStep.run (m : MonotoneStep S A) : Nat → S → List A → S
  | 0, s, _ => s
  | _n + 1, s, [] => s
  | n + 1, s, a :: as => m.run n (m.step s a) as

/-- fuel 给出轮次上界。 -/
theorem MonotoneStep.run_turn_le (m : MonotoneStep S A) :
    ∀ (n : Nat) (s : S) (as : List A),
      m.turn (m.run n s as) ≤ m.turn s + n
  | 0, s, as => by simp [MonotoneStep.run]
  | n + 1, s, as => by
      cases as with
      | nil => simp [MonotoneStep.run]
      | cons a as =>
          simp [MonotoneStep.run]
          have h1 := m.turn_le s a
          have h2 := MonotoneStep.run_turn_le m n (m.step s a) as
          omega

/-- 成本不会倒退。 -/
theorem MonotoneStep.run_cost_ge (m : MonotoneStep S A) :
    ∀ (n : Nat) (s : S) (as : List A),
      m.cost s ≤ m.cost (m.run n s as)
  | 0, s, as => by simp [MonotoneStep.run]
  | n + 1, s, as => by
      cases as with
      | nil => simp [MonotoneStep.run]
      | cons a as =>
          simp [MonotoneStep.run]
          exact Nat.le_trans (m.cost_mono s a)
            (MonotoneStep.run_cost_ge m n (m.step s a) as)

/-! ## 4. LogAlgebra：事件日志投影 -/

structure LogAlgebra (E M : Type) where
  toMsg : E → Option M
  derive : List E → List M
  derive_nil : derive [] = []
  derive_none : ∀ e es, toMsg e = none → derive (e :: es) = derive es
  derive_some : ∀ e es m, toMsg e = some m → derive (e :: es) = m :: derive es

/-- 投影对追加同态。 -/
theorem LogAlgebra.derive_append (la : LogAlgebra E M) (xs ys : List E) :
    la.derive (xs ++ ys) = la.derive xs ++ la.derive ys := by
  induction xs with
  | nil => simp [la.derive_nil]
  | cons x xs ih =>
      cases h : la.toMsg x with
      | none =>
          rw [List.cons_append, la.derive_none x (xs ++ ys) h,
              la.derive_none x xs h, ih]
      | some m =>
          rw [List.cons_append, la.derive_some x (xs ++ ys) m h,
              la.derive_some x xs m h, ih]
          simp

/-- 不可见事件不改变模型历史。 -/
theorem LogAlgebra.derive_invisible (la : LogAlgebra E M) (e : E) (xs : List E)
    (h : la.toMsg e = none) : la.derive (xs ++ [e]) = la.derive xs := by
  rw [la.derive_append]
  have hsingle : la.derive [e] = [] := by
    rw [la.derive_none e [] h, la.derive_nil]
  rw [hsingle, List.append_nil]

/-- 可见事件恰好在历史尾部追加一条消息。 -/
theorem LogAlgebra.derive_visible (la : LogAlgebra E M) (e : E) (m : M)
    (xs : List E) (h : la.toMsg e = some m) :
    la.derive (xs ++ [e]) = la.derive xs ++ [m] := by
  rw [la.derive_append]
  have hsingle : la.derive [e] = [m] := by
    rw [la.derive_some e [] m h, la.derive_nil]
  rw [hsingle]

/-- Model-visible means logged：每条投影消息都有日志事件作为见证。 -/
theorem LogAlgebra.derive_witness (la : LogAlgebra E M) (xs : List E)
    (m : M) (hm : m ∈ la.derive xs) :
    ∃ e, e ∈ xs ∧ la.toMsg e = some m := by
  induction xs with
  | nil =>
      rw [la.derive_nil] at hm
      simp at hm
  | cons x xs ih =>
      cases h : la.toMsg x with
      | none =>
          rw [la.derive_none x xs h] at hm
          obtain ⟨e, he, hte⟩ := ih hm
          exact ⟨e, by simp [he], hte⟩
      | some m' =>
          rw [la.derive_some x xs m' h] at hm
          simp only [List.mem_cons] at hm
          rcases hm with rfl | hm
          · exact ⟨x, by simp, h⟩
          · obtain ⟨e, he, hte⟩ := ih hm
            exact ⟨e, by simp [he], hte⟩

structure Compaction (E : Type) where
  summary : E
  firstKept : Nat

/-- 压缩后的日志：摘要事件 + 从 `firstKept` 起的保留项。 -/
def project (log : List E) (c : Compaction E) : List E :=
  c.summary :: log.drop c.firstKept

theorem project_head (log : List E) (c : Compaction E) :
    (project log c).head? = some c.summary := rfl

theorem project_kept (log : List E) (c : Compaction E) :
    (project log c).drop 1 = log.drop c.firstKept := rfl

/-- 压缩投影 = 摘要消息 + 保留段投影。 -/
theorem LogAlgebra.derive_projected (la : LogAlgebra E M) (log : List E)
    (c : Compaction E) (m : M) (h : la.toMsg c.summary = some m) :
    la.derive (project log c) = m :: la.derive (log.drop c.firstKept) := by
  unfold project
  rw [la.derive_some c.summary (log.drop c.firstKept) m h]

/-! ## 5. RegistryAlgebra：可逆插件注册 -/

structure RegistryAlgebra (R : Type) where
  owner : R → Nat
  mount : List R → List R → List R
  unmount : Nat → List R → List R
  mount_append : ∀ a b s, mount (a ++ b) s = mount b (mount a s)
  unmount_append : ∀ o a b, unmount o (a ++ b) = unmount o a ++ unmount o b
  unmount_clean : ∀ o s, (∀ r ∈ s, owner r ≠ o) → unmount o s = s
  lifo : ∀ p q sp sq base,
    p ≠ q →
    (∀ r ∈ base, owner r ≠ p ∧ owner r ≠ q) →
    (∀ r ∈ sp, owner r = p) →
    (∀ r ∈ sq, owner r = q) →
    unmount p (unmount q (mount sq (mount sp base))) = base

/-! ## 6. GateAlgebra：执行门控 -/

inductive Check where
  | allow
  | ask
  | deny
  deriving Repr, DecidableEq

inductive BrokerDecision (I : Type) where
  | allow
  | modify (input : I)
  | deny
  | escalate
  deriving Repr

structure Execution (I : Type) where
  executed : Bool
  input : I
  deriving Repr

/-- 同步策略 + 可选 broker 的最终执行。 -/
def gateRun (check : Check) (broker : Option (BrokerDecision I))
    (original : I) : Execution I :=
  match check with
  | .allow => { executed := true, input := original }
  | .deny => { executed := false, input := original }
  | .ask =>
      match broker with
      | none => { executed := false, input := original }
      | some .allow => { executed := true, input := original }
      | some (.modify newInput) => { executed := true, input := newInput }
      | some .deny => { executed := false, input := original }
      | some .escalate => { executed := false, input := original }

theorem gateRun_deny_no_exec (broker : Option (BrokerDecision I)) (input : I) :
    (gateRun .deny broker input).executed = false := rfl

theorem gateRun_ask_none_no_exec (input : I) :
    (gateRun .ask none input).executed = false := rfl

theorem gateRun_broker_deny_no_exec (input : I) :
    (gateRun .ask (some .deny) input).executed = false := rfl

theorem gateRun_broker_escalate_no_exec (input : I) :
    (gateRun .ask (some .escalate) input).executed = false := rfl

theorem gateRun_modify_executes (input newInput : I) :
    (gateRun .ask (some (.modify newInput)) input).executed = true := rfl

theorem gateRun_modify_input (input newInput : I) :
    (gateRun .ask (some (.modify newInput)) input).input = newInput := rfl

theorem gateRun_allow_executes (broker : Option (BrokerDecision I)) (input : I) :
    (gateRun .allow broker input).executed = true := rfl

/-- 门控契约：具体 harness 用自己的 Check/Broker 类型接入。 -/
structure GateAlgebra (C B I : Type) where
  deny : C
  ask : C
  brokerDeny : B
  modify : I → B
  run : C → Option B → I → Execution I
  deny_no_exec : ∀ b i, (run deny b i).executed = false
  ask_none_no_exec : ∀ i, (run ask none i).executed = false
  broker_deny_no_exec : ∀ i, (run ask (some brokerDeny) i).executed = false
  modify_executes : ∀ i j, (run ask (some (modify j)) i).executed = true
  modify_input : ∀ i j, (run ask (some (modify j)) i).input = j

/-- 规范 gate 满足契约。 -/
def gateAlgebra (I : Type) : GateAlgebra Check (BrokerDecision I) I where
  deny := .deny
  ask := .ask
  brokerDeny := .deny
  modify := .modify
  run := gateRun
  deny_no_exec := gateRun_deny_no_exec
  ask_none_no_exec := gateRun_ask_none_no_exec
  broker_deny_no_exec := gateRun_broker_deny_no_exec
  modify_executes := gateRun_modify_executes
  modify_input := gateRun_modify_input

/-! ## 7. PlanAlgebra：模式单调收紧 -/

structure PlanAlgebra (Mode Tool : Type) where
  allows : Mode → Tool → Bool
  plan : Mode
  plan_subset : ∀ m t, allows plan t = true → allows m t = true

end Harness
