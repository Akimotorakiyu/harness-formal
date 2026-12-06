/-!
# DeepSeek Harness 的设计思想：一个可机器检查的形式化

DeepSeek Harness（`dsh`）的核心口号是 **everything is a plugin**：基于 Cordis，
插件向共享 context 贡献可逆的 effect；会话日志是唯一事实来源；模型历史由日志投影；
turn/step 生命周期、waterfall 拦截、工具管线、capability seam、agent scope 都是可替换的机制。

本文件形式化六组主张：

1. **可逆插件**：挂载即追加，卸载只移除自己的注册；不同插件互不干扰；
   LIFO 卸载回到挂载前。
2. **作用域隔离**：global 注册对所有 agent 可见；scoped 注册只对所属 agent 可见；
   卸载某 agent 的作用域不会留下它的注册。
3. **日志即事实**：模型历史是日志的纯投影；不可见事件不改投影；
   投影里的每条消息都能在日志里找到见证事件（model-visible means logged）；
   压缩插入一条**被记录**的摘要事件，只替换前缀，原日志保留。
4. **Waterfall**：middleware 链可结合，identity 委托，不调用 `next` 即短路。
5. **Turn/step**：claim 线性消耗输入；reject 不产生 step；只有无欠账时才能关闭 turn。
6. **Seam / pipeline**：只要两个 provider 在接口上行为相同，consumer 可替换；
   pre-execute 拒绝时工具体不执行；post-execute 不能重新触发执行。

不形式化：TypeScript 运行时、Cordis 的异步 fiber 调度、网络流、持久化后端、
并行工具调度与取消竞态。这里证明的是架构承诺的代数不变量。
-/

namespace DSH

/-! ## 1. 可逆插件注册表 -/

structure Reg where
  owner : Nat
  key : String
  value : String
  deriving Repr, DecidableEq

abbrev Registry := List Reg

/-- 挂载 = 追加。 -/
def mount (new : Registry) (s : Registry) : Registry := s ++ new

/-- 先挂 a 再挂 b = 一次挂载 a ++ b（挂载顺序与列表顺序相反）。 -/
theorem mount_append (a b s : Registry) :
    mount (a ++ b) s = mount b (mount a s) := by
  simp [mount, List.append_assoc]

/-- 卸载只移除属于 `owner` 的注册。 -/
def unmount (owner : Nat) : Registry → Registry
  | [] => []
  | r :: rs =>
      if r.owner = owner then unmount owner rs
      else r :: unmount owner rs

@[simp] theorem unmount_nil (owner : Nat) : unmount owner [] = [] := rfl

@[simp] theorem unmount_cons_self (owner : Nat) (r : Reg) (rs : Registry)
    (h : r.owner = owner) : unmount owner (r :: rs) = unmount owner rs := by
  simp [unmount, h]

@[simp] theorem unmount_cons_other (owner : Nat) (r : Reg) (rs : Registry)
    (h : r.owner ≠ owner) : unmount owner (r :: rs) = r :: unmount owner rs := by
  simp [unmount, h]

/-- 卸载对追加分配。 -/
theorem unmount_append (owner : Nat) : ∀ a b : Registry,
    unmount owner (a ++ b) = unmount owner a ++ unmount owner b
  | [], b => by simp
  | r :: rs, b => by
      by_cases h : r.owner = owner <;>
        simp [unmount, h, unmount_append owner rs b]

/-- 若一段注册都不属于 `owner`，卸载是恒等。 -/
theorem unmount_of_clean (owner : Nat) : ∀ s : Registry,
    (∀ r ∈ s, r.owner ≠ owner) → unmount owner s = s
  | [], _ => rfl
  | r :: rs, h => by
      have hr : r.owner ≠ owner := h r (by simp)
      have hrest : ∀ x ∈ rs, x.owner ≠ owner := fun x hx => h x (by simp [hx])
      simp [unmount, hr, unmount_of_clean owner rs hrest]

/-- 挂载自己的注册后立即卸载，回到挂载前（前提：旧状态里没有自己的注册）。 -/
theorem unmount_mount_self (owner : Nat) (s new : Registry)
    (hs : ∀ r ∈ s, r.owner ≠ owner)
    (hn : ∀ r ∈ new, r.owner = owner) :
    unmount owner (mount new s) = s := by
  unfold mount
  rw [unmount_append]
  have hnew : unmount owner new = [] := by
    induction new with
    | nil => rfl
    | cons r rs ih =>
        have hr : r.owner = owner := hn r (by simp)
        have hrest : ∀ x ∈ rs, x.owner = owner := fun x hx => hn x (by simp [hx])
        simp [unmount, hr, ih hrest]
  have hs' : unmount owner s = s := unmount_of_clean owner s hs
  rw [hnew, hs']
  simp

/-- 卸载别的 owner 与自己挂载可交换：插件之间互不干扰。 -/
theorem unmount_mount_other (owner other : Nat) (h : owner ≠ other)
    (new : Registry) (hn : ∀ r ∈ new, r.owner = other) (s : Registry) :
    unmount owner (mount new s) = mount new (unmount owner s) := by
  unfold mount
  rw [unmount_append]
  have hnew : unmount owner new = new := by
    apply unmount_of_clean
    intro r hr heq
    have hp : r.owner = other := hn r hr
    rw [hp] at heq
    exact h heq.symm
  rw [hnew]

/-- 不同 owner 的卸载互相交换。 -/
theorem unmount_comm (a b : Nat) (hab : a ≠ b) (s : Registry) :
    unmount a (unmount b s) = unmount b (unmount a s) := by
  induction s with
  | nil => rfl
  | cons r rs ih =>
      by_cases har : r.owner = a
      · have hbr : r.owner ≠ b := by
          intro hb
          rw [har] at hb
          exact hab hb
        rw [unmount_cons_other b r rs hbr,
            unmount_cons_self a r (unmount b rs) har,
            unmount_cons_self a r rs har]
        exact ih
      · by_cases hbr : r.owner = b
        · have hra : r.owner ≠ a := har
          rw [unmount_cons_self b r rs hbr,
              unmount_cons_other a r rs hra,
              unmount_cons_self b r (unmount a rs) hbr]
          exact ih
        · rw [unmount_cons_other b r rs hbr,
              unmount_cons_other a r (unmount b rs) har,
              unmount_cons_other a r rs har,
              unmount_cons_other b r (unmount a rs) hbr]
          exact congrArg (List.cons r) ih

/-- LIFO 卸载：先卸后挂的 q，再卸先挂的 p，回到挂载前。 -/
theorem lifo_dispose (p q : Nat) (hpq : p ≠ q)
    (sp sq base : Registry)
    (hbase : ∀ r ∈ base, r.owner ≠ p ∧ r.owner ≠ q)
    (hsp : ∀ r ∈ sp, r.owner = p)
    (hsq : ∀ r ∈ sq, r.owner = q) :
    unmount p (unmount q (mount sq (mount sp base))) = base := by
  have hq_clean : ∀ r ∈ mount sp base, r.owner ≠ q := by
    intro r hr
    rcases List.mem_append.mp hr with hb | hs
    · exact (hbase r hb).2
    · have hp : r.owner = p := hsp r hs
      intro hq
      rw [hp] at hq
      exact hpq hq
  have h1 : unmount q (mount sq (mount sp base)) = mount sp base :=
    unmount_mount_self q (mount sp base) sq hq_clean hsq
  rw [h1]
  exact unmount_mount_self p base sp (fun r hr => (hbase r hr).1) hsp

/-! ## 2. 作用域：global 与 per-agent -/

structure ScopedReg where
  scope : Option Nat
  key : String
  value : String
  deriving Repr, DecidableEq

abbrev Layers := List ScopedReg

/-- agent `a` 能看到的层：global 全部，加上 scope 正好是 `a` 的。 -/
def visible (a : Nat) : Layers → List ScopedReg
  | [] => []
  | r :: rs =>
      match r.scope with
      | none => r :: visible a rs
      | some b => if b = a then r :: visible a rs else visible a rs

/-- 可见项都来自层本身。 -/
theorem visible_subset (a : Nat) : ∀ ls : Layers, ∀ r ∈ visible a ls, r ∈ ls
  | [], r, h => by simp [visible] at h
  | r :: rs, x, h => by
      simp only [visible] at h
      split at h
      · rcases List.mem_cons.mp h with rfl | h'
        · simp
        · exact List.mem_cons_of_mem _ (visible_subset a rs x h')
      · split at h
        · rcases List.mem_cons.mp h with rfl | h'
          · simp
          · exact List.mem_cons_of_mem _ (visible_subset a rs x h')
        · exact List.mem_cons_of_mem _ (visible_subset a rs x h)

/-- global 注册对所有 agent 可见。 -/
theorem visible_global_register (a : Nat) (r : ScopedReg) (hr : r.scope = none)
    (ls : Layers) : visible a (r :: ls) = r :: visible a ls := by
  simp [visible, hr]

/-- 自己的 scoped 注册对本 agent 可见。 -/
theorem visible_own_register (a : Nat) (r : ScopedReg) (hr : r.scope = some a)
    (ls : Layers) : visible a (r :: ls) = r :: visible a ls := by
  simp [visible, hr]

/-- 自己的 scoped 注册确实出现在自己的可见层里。 -/
theorem visible_own_mem (a : Nat) (r : ScopedReg) (ls : Layers)
    (hr : r.scope = some a) : r ∈ visible a (r :: ls) := by
  rw [visible_own_register a r hr ls]
  simp

/-- 别的 agent 的 scoped 注册对本 agent 不可见。 -/
theorem visible_other_register (a b : Nat) (hab : a ≠ b) (r : ScopedReg)
    (hr : r.scope = some b) (ls : Layers) :
    visible a (r :: ls) = visible a ls := by
  have hba : b ≠ a := fun h => hab h.symm
  simp [visible, hr, hba]

/-- 卸载某个 scope：移除该 agent 的全部 scoped 注册。 -/
def disposeScope (a : Nat) : Layers → Layers
  | [] => []
  | r :: rs =>
      if r.scope = some a then disposeScope a rs
      else r :: disposeScope a rs

theorem disposeScope_subset (a : Nat) : ∀ ls : Layers,
    ∀ r ∈ disposeScope a ls, r ∈ ls
  | [], r, h => by simp [disposeScope] at h
  | r :: rs, x, h => by
      simp only [disposeScope] at h
      split at h
      · exact List.mem_cons_of_mem _ (disposeScope_subset a rs x h)
      · rcases List.mem_cons.mp h with rfl | h'
        · simp
        · exact List.mem_cons_of_mem _ (disposeScope_subset a rs x h')

/-- 卸载自己的 scope 后，自己的注册不再可见（前提：该注册原本不在更底层）。 -/
theorem own_registration_gone_after_dispose (a : Nat) (r : ScopedReg) (ls : Layers)
    (hr : r.scope = some a) (hrs : r ∉ ls) :
    r ∉ visible a (disposeScope a (r :: ls)) := by
  have hdisp : disposeScope a (r :: ls) = disposeScope a ls := by
    simp [disposeScope, hr]
  rw [hdisp]
  intro hmem
  exact hrs (disposeScope_subset a ls r (visible_subset a (disposeScope a ls) r hmem))

/-! ## 3. 会话日志与模型历史投影 -/

/-- 日志事件：生命周期、模型可见消息、log-only 记录、压缩摘要。 -/
inductive Event where
  | turnStart
  | turnEnd
  | stepStart
  | stepEnd
  | user (text : String)
  | assistant (text : String)
  | toolCall (id : Nat)
  | toolResult (id : Nat)
  | system (text : String)
  | header
  | compaction (summary : String)
  | logOnly (text : String)
  deriving Repr, DecidableEq

/-- 模型可见的历史单元。 -/
inductive Msg where
  | user (text : String)
  | assistant (text : String)
  | toolCall (id : Nat)
  | toolResult (id : Nat)
  | system (text : String)
  | summary (text : String)
  deriving Repr, DecidableEq

/-- 事件到模型消息的投影；生命周期与 log-only 事件没有投影。 -/
def toMsg : Event → Option Msg
  | .user t => some (.user t)
  | .assistant t => some (.assistant t)
  | .toolCall id => some (.toolCall id)
  | .toolResult id => some (.toolResult id)
  | .system t => some (.system t)
  | .compaction s => some (.summary s)
  | _ => none

/-- 模型历史 = 日志的纯投影。 -/
def derive : List Event → List Msg
  | [] => []
  | e :: es =>
      match toMsg e with
      | none => derive es
      | some m => m :: derive es

theorem derive_append (xs ys : List Event) : derive (xs ++ ys) = derive xs ++ derive ys := by
  induction xs with
  | nil => simp [derive]
  | cons e es ih =>
      cases h : toMsg e <;> simp [derive, h, ih]

/-- 不可见事件不改变模型历史。 -/
theorem derive_invisible (e : Event) (h : toMsg e = none) (xs : List Event) :
    derive (xs ++ [e]) = derive xs := by
  rw [derive_append]
  simp [derive, h]

/-- 可见事件恰好在历史尾部追加一条消息。 -/
theorem derive_visible (e : Event) (m : Msg) (h : toMsg e = some m) (xs : List Event) :
    derive (xs ++ [e]) = derive xs ++ [m] := by
  rw [derive_append]
  simp [derive, h]

/-- Model-visible means logged：投影里的每条消息都有日志事件作为见证。 -/
theorem derive_witness (xs : List Event) :
    ∀ m ∈ derive xs, ∃ e, e ∈ xs ∧ toMsg e = some m := by
  induction xs with
  | nil => simp [derive]
  | cons e es ih =>
      intro m hm
      cases h : toMsg e with
      | none =>
          simp [derive, h] at hm
          obtain ⟨w, hw, hwm⟩ := ih m hm
          exact ⟨w, by simp [hw], hwm⟩
      | some m' =>
          simp [derive, h] at hm
          rcases hm with rfl | hm
          · exact ⟨e, by simp, h⟩
          · obtain ⟨w, hw, hwm⟩ := ih m hm
            exact ⟨w, by simp [hw], hwm⟩

structure Compaction where
  summary : String
  firstKept : Nat
  deriving Repr

/-- 压缩后的日志：摘要事件 + 从 `firstKept` 起的保留项。原日志仍由 store 持有。 -/
def projectLog (log : List Event) (c : Compaction) : List Event :=
  Event.compaction c.summary :: log.drop c.firstKept

/-- 压缩返回 (原日志, 投影)；事实来源不被改写。 -/
def compact (log : List Event) (c : Compaction) : List Event × List Event :=
  (log, projectLog log c)

theorem compact_preserves_log (log : List Event) (c : Compaction) :
    (compact log c).1 = log := rfl

/-- 摘要本身是一条被记录的日志事件。 -/
theorem compaction_logged (log : List Event) (c : Compaction) :
    Event.compaction c.summary ∈ projectLog log c := by
  simp [projectLog]

/-- 压缩后的投影 = 摘要消息 + 保留段的投影：没有隐藏的改写。 -/
theorem derive_projected (log : List Event) (c : Compaction) :
    derive (projectLog log c) = Msg.summary c.summary :: derive (log.drop c.firstKept) := by
  simp [projectLog, derive, toMsg]

/-- 压缩只丢弃前缀：保留段与原始日志的对应段完全一致。 -/
theorem projected_kept_eq (log : List Event) (c : Compaction) :
    (projectLog log c).drop 1 = log.drop c.firstKept := by
  simp [projectLog]

/-- 压缩后保留段里的模型可见消息仍能在原日志中找到见证。 -/
theorem compacted_kept_witness (log : List Event) (c : Compaction)
    (m : Msg) (hm : m ∈ derive (log.drop c.firstKept)) :
    ∃ e, e ∈ log.drop c.firstKept ∧ toMsg e = some m :=
  derive_witness (log.drop c.firstKept) m hm

/-- 生命周期事件不进入模型历史。 -/
theorem lifecycle_invisible (e : Event)
    (h : e = Event.turnStart ∨ e = Event.turnEnd ∨ e = Event.stepStart ∨ e = Event.stepEnd) :
    toMsg e = none := by
  rcases h with rfl | rfl | rfl | rfl <;> rfl

/-! ## 4. Waterfall：around-middleware -/

abbrev Handler (A B : Type) := A → (A → B) → B

/-- 注册顺序执行：每个 handler 收到 `next`，调用它才委托。 -/
def chain : List (Handler A B) → (A → B) → A → B
  | [], final => final
  | h :: hs, final => fun a => h a (chain hs final)

theorem chain_nil (final : A → B) : chain ([] : List (Handler A B)) final = final := rfl

theorem chain_cons (h : Handler A B) (hs : List (Handler A B)) (final : A → B) :
    chain (h :: hs) final = fun a => h a (chain hs final) := rfl

/-- middleware 链的结合律。 -/
theorem chain_append (hs hs' : List (Handler A B)) (final : A → B) :
    chain (hs ++ hs') final = chain hs (chain hs' final) := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
      funext a
      simp [chain, ih]

/-- 只委托、不改写的 handler 等价于没装。 -/
def identityHandler : Handler A B := fun a next => next a

theorem chain_identity (hs : List (Handler A B)) (final : A → B) :
    chain (identityHandler :: hs) final = chain hs final := by
  funext a
  rfl

/-- 不调用 `next` 即短路：下游 handler 不影响返回值。 -/
theorem chain_short_circuit (h : Handler A B) (hs : List (Handler A B))
    (final : A → B) (a : A) (v : B) (hshort : ∀ next, h a next = v) :
    chain (h :: hs) final a = v := by
  simp [chain, hshort]

/-! ## 5. Turn / step：claim 线性、reject 无 step、无欠账才关闭 -/

structure Work where
  queued : List Msg
  toolCalls : List Nat
  steps : Nat
  turnOpen : Bool
  deriving Repr

/-- claim 队首；空队列则无事可 claim。 -/
def claim (w : Work) : Option (Msg × Work) :=
  match w.queued with
  | [] => none
  | m :: rest => some (m, { w with queued := rest })

/-- claim 恰好消耗队首。 -/
theorem claim_consumes (w w' : Work) (m : Msg) (h : claim w = some (m, w')) :
    ∃ rest, w.queued = m :: rest ∧ w'.queued = rest := by
  cases hq : w.queued with
  | nil => simp [claim, hq] at h
  | cons x xs =>
      simp [claim, hq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨xs, rfl, rfl⟩

/-- claim 后队列长度减一。 -/
theorem claim_length (w w' : Work) (m : Msg) (h : claim w = some (m, w')) :
    w'.queued.length + 1 = w.queued.length := by
  obtain ⟨rest, hq, hq'⟩ := claim_consumes w w' m h
  simp [hq, hq']

/-- 关闭条件：没有排队输入，也没有待执行的工具调用。 -/
def canClose (w : Work) : Bool := w.queued.isEmpty && w.toolCalls.isEmpty

theorem canClose_iff (w : Work) :
    canClose w = true ↔ w.queued = [] ∧ w.toolCalls = [] := by
  simp [canClose, List.isEmpty_iff]

/-- pre-step 的决策。 -/
inductive Decision where
  | reject
  | enter
  deriving Repr, DecidableEq

/-- 一个 step = 一次模型请求 + 它调用的工具。 -/
def runStep (w : Work) : Work :=
  { w with steps := w.steps + 1, toolCalls := [] }

/-- reject 的 first claim 关闭 turn，不产生 step。 -/
def preStep (d : Decision) (w : Work) : Work :=
  match d with
  | .reject => { w with turnOpen := false }
  | .enter => runStep w

theorem reject_adds_no_step (w : Work) : (preStep .reject w).steps = w.steps := rfl

theorem enter_adds_one_step (w : Work) : (preStep .enter w).steps = w.steps + 1 := rfl

theorem runStep_clears_tools (w : Work) : (runStep w).toolCalls = [] := rfl

/-- 关闭 turn 需要无欠账。 -/
def closeTurn (w : Work) : Option Work :=
  if canClose w then some { w with turnOpen := false } else none

theorem close_requires_no_owed (w w' : Work) (h : closeTurn w = some w') :
    w.queued = [] ∧ w.toolCalls = [] := by
  unfold closeTurn at h
  by_cases hc : canClose w = true
  · exact (canClose_iff w).mp hc
  · simp [hc] at h

/-- 有欠账时 turn 不能关闭。 -/
theorem closeTurn_none (w : Work) (h : w.queued ≠ [] ∨ w.toolCalls ≠ []) :
    closeTurn w = none := by
  unfold closeTurn
  have hc : canClose w = false := by
    rcases h with hq | ht
    · simp [canClose, List.isEmpty_iff, hq]
    · simp [canClose, List.isEmpty_iff, ht]
  simp [hc]

/-! ## 6. Capability seam 与工具管线 -/

structure Provider where
  read : String → String
  write : String → String

/-- 一个只依赖 seam 的 consumer。 -/
def consumer (p : Provider) (x : String) : String :=
  p.write (p.read x)

/-- 两个 provider 在接口上行为一致时，consumer 不可区分。 -/
theorem provider_substitution (p q : Provider)
    (hr : ∀ x, p.read x = q.read x) (hw : ∀ x, p.write x = q.write x) :
    consumer p = consumer q := by
  funext x
  simp [consumer, hr, hw]

inductive ToolDecision where
  | allow
  | deny
  deriving Repr, DecidableEq

structure Execution where
  executed : Bool
  output : String
  deriving Repr

/-- 带执行计数的管线：deny 时计数不变，证明工具体没有被执行。 -/
def runTool (d : ToolDecision) (body : Unit → String) (count : Nat) : Nat × Execution :=
  match d with
  | .allow => (count + 1, { executed := true, output := body () })
  | .deny => (count, { executed := false, output := "denied" })

theorem deny_skips_body (body : Unit → String) (count : Nat) :
    (runTool .deny body count).1 = count := rfl

theorem allow_runs_body (body : Unit → String) (count : Nat) :
    (runTool .allow body count).1 = count + 1 := rfl

theorem deny_produces_result (body : Unit → String) (count : Nat) :
    (runTool .deny body count).2.output = "denied" := rfl

/-- post-execute 只能改写结果，不能把未执行变成已执行。 -/
def postExecute (f : Execution → Execution) (r : Execution) : Execution :=
  { f r with executed := r.executed }

theorem post_cannot_execute (f : Execution → Execution) (r : Execution) :
    (postExecute f r).executed = r.executed := rfl

/-! ## 7. 汇总 -/

/-- dsh 的核心不变量可以同时成立。 -/
theorem dsh_invariants
    (p q : Nat) (hpq : p ≠ q) (sp sq base : Registry)
    (hbase : ∀ r ∈ base, r.owner ≠ p ∧ r.owner ≠ q)
    (hsp : ∀ r ∈ sp, r.owner = p) (hsq : ∀ r ∈ sq, r.owner = q)
    (a b : Nat) (hab : a ≠ b) (r : ScopedReg) (hr : r.scope = some b) (ls : Layers)
    (log : List Event) (c : Compaction)
    (hs hs' : List (Handler String String)) (final : String → String)
    (w : Work) (m : Msg) (mind : m ∈ derive log)
    (body : Unit → String) (count : Nat)
    (pl pr : Provider) (hrd : ∀ x, pl.read x = pr.read x) (hwr : ∀ x, pl.write x = pr.write x) :
    unmount p (unmount q (mount sq (mount sp base))) = base ∧
    visible a (r :: ls) = visible a ls ∧
    (∃ e, e ∈ log ∧ toMsg e = some m) ∧
    (compact log c).1 = log ∧
    derive (projectLog log c) = Msg.summary c.summary :: derive (log.drop c.firstKept) ∧
    chain (hs ++ hs') final = chain hs (chain hs' final) ∧
    (preStep .reject w).steps = w.steps ∧
    consumer pl = consumer pr ∧
    (runTool .deny body count).1 = count ∧
    (postExecute id { executed := false, output := "x" }).executed = false := by
  refine ⟨lifo_dispose p q hpq sp sq base hbase hsp hsq,
          visible_other_register a b hab r hr ls,
          derive_witness log m mind,
          compact_preserves_log log c,
          derive_projected log c,
          chain_append hs hs' final,
          reject_adds_no_step w,
          provider_substitution pl pr hrd hwr,
          deny_skips_body body count,
          rfl⟩

end DSH
