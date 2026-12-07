/-!
# Pi 的设计思想：一个可机器检查的形式化

Pi（`earendil-works/pi`）与 FreeHand 是两种相反的取舍：FreeHand 把一切决定交给模型，
Pi 把 harness 做成可扩展的骨架——会话是一棵树、上下文是活动分支的投影、
压缩在合法切点插入摘要、steering 与 follow-up 分队列、系统提示词按 section 增量更新。

本文件形式化 Pi 的五组主张：

1. **分支即上下文**：树只追加；活动分支是一条 parent 链；追加由 `nextParentOk`
   门控并保持良构（`Session.WellFormed`），压缩/切换活动分支不删除 store，
   切换的新分支必须来自 store。
2. **压缩安全**：切点以「turn/批次」为单位，工具调用与结果作为原子 `toolBatch`
   一起保留；摘要只替换前缀。
3. **阈值精确**：`contextTokens > contextWindow - reserveTokens` 是压缩触发的充要条件，
   `compactIfNeeded` 是读取该阈值的真实转移。
4. **队列顺序**：steering 先于 follow-up；有工具工作时绝不消费 follow-up；
   投递只减不增；中止原样退回队列。
5. **提示词增量**：section 的 diff/apply 精确复原当前提示词；
   hidden tool 不出现在声明里；未信任目录不加载项目资源；
   压缩累计的文件操作不会丢失旧记录。

不形式化的部分：模型行为、工具语义、网络/流式细节、扩展的 TypeScript 运行时。
-/

namespace Pi

/-! ## 1. 会话树与活动分支 -/

/-- 会话条目的种类；工具调用与结果被合并为一个原子批次。 -/
inductive Kind where
  | user
  | assistant
  | toolBatch (ids : List Nat)
  | compaction (summary : String)
  | branchSummary (summary : String)
  deriving Repr, DecidableEq

structure Entry where
  id : Nat
  parent : Option Nat
  kind : Kind
  deriving Repr, DecidableEq

/-- 一条分支：相邻条目满足 `child.parent = some parent.id`。 -/
def Chain : List Entry → Prop
  | [] => True
  | e :: rest =>
      match rest with
      | [] => True
      | n :: _ => n.parent = some e.id ∧ Chain rest

def lastId : List Entry → Option Nat
  | [] => none
  | [e] => some e.id
  | _ :: rest => lastId rest

/-- 新条目接在分支末尾时，parent 必须指向当前末尾（空分支则必须是根）。 -/
def nextParentOk (b : List Entry) (e : Entry) : Prop :=
  match lastId b with
  | none => e.parent = none
  | some id => e.parent = some id

/-- 向分支追加一个条目仍然保持链结构。 -/
theorem chain_append (b : List Entry) (e : Entry) (hb : Chain b) (hp : nextParentOk b e) :
    Chain (b ++ [e]) := by
  induction b with
  | nil => simp [Chain]
  | cons a rest ih =>
      cases rest with
      | nil =>
          simp [Chain, nextParentOk, lastId] at hp ⊢
          exact hp
      | cons b rest' =>
          simp only [Chain] at hb ⊢
          obtain ⟨hbab, htail⟩ := hb
          have hp' : nextParentOk (b :: rest') e := by
            simpa [nextParentOk, lastId] using hp
          exact ⟨hbab, ih htail hp'⟩

/-- 会话 = 持久 store + 当前活动分支。 -/
structure Session where
  store : List Entry
  active : List Entry
  deriving Repr

namespace Session

/-- 会话良构：活动分支是一条链，并且分支上的每个条目都在持久 store 里。 -/
structure WellFormed (s : Session) : Prop where
  chain : Chain s.active
  subset : ∀ e, e ∈ s.active → e ∈ s.store

end Session

/-- 追加只扩展 store 与活动分支；调用方必须证明新条目接在活动分支末尾。 -/
def appendActive (s : Session) (e : Entry) (_h : nextParentOk s.active e) : Session :=
  { store := s.store ++ [e], active := s.active ++ [e] }

theorem append_active_eq (s : Session) (e : Entry) (h : nextParentOk s.active e) :
    (appendActive s e h).active = s.active ++ [e] := rfl

theorem append_store_eq (s : Session) (e : Entry) (h : nextParentOk s.active e) :
    (appendActive s e h).store = s.store ++ [e] := rfl

/-- 旧活动分支是新活动分支的前缀：已有历史不被改写。 -/
theorem old_active_still_present (s : Session) (e : Entry) (h : nextParentOk s.active e)
    (x : Entry) (hx : x ∈ s.active) : x ∈ (appendActive s e h).active := by
  simp [appendActive, hx]

/-- 新条目确实进入持久 store。 -/
theorem appended_entry_in_store (s : Session) (e : Entry) (h : nextParentOk s.active e) :
    e ∈ (appendActive s e h).store := by
  simp [appendActive]

/-- 合法追加保持活动分支的链结构。 -/
theorem appendActive_chain (s : Session) (e : Entry) (h : nextParentOk s.active e)
    (hc : Chain s.active) : Chain (appendActive s e h).active := by
  simpa [appendActive] using chain_append s.active e hc h

/-- 在链上追加合法条目，良构性保持。 -/
theorem appendActive_wellFormed (s : Session) (e : Entry) (h : nextParentOk s.active e)
    (hwf : s.WellFormed) : (appendActive s e h).WellFormed := by
  refine ⟨appendActive_chain s e h hwf.chain, ?_⟩
  · intro x hx
    simp only [appendActive, List.mem_append, List.mem_singleton] at hx ⊢
    rcases hx with hx | rfl
    · exact Or.inl (hwf.subset x hx)
    · exact Or.inr rfl

/-- 切换活动分支只改变视图，不改变 store；新分支必须来自 store。 -/
def switchActive (s : Session) (b : List Entry) (_h : ∀ e, e ∈ b → e ∈ s.store) : Session :=
  { s with active := b }

theorem switch_preserves_store (s : Session) (b : List Entry)
    (h : ∀ e, e ∈ b → e ∈ s.store) :
    (switchActive s b h).store = s.store := rfl

/-- 切换之后活动分支上的条目仍然都在 store 里。 -/
theorem switch_active_subset_store (s : Session) (b : List Entry)
    (h : ∀ e, e ∈ b → e ∈ s.store) :
    ∀ e, e ∈ (switchActive s b h).active → e ∈ (switchActive s b h).store := by
  intro x hx
  have hxb : x ∈ b := by simpa [switchActive] using hx
  simpa [switchActive] using h x hxb

/-- 压缩只替换活动分支的前缀，原始条目仍留在 store。 -/
def compactActive (s : Session) (summary : Entry) (kept : List Entry) : Session :=
  { s with active := summary :: kept }

theorem compact_preserves_store (s : Session) (summary : Entry) (kept : List Entry) :
    (compactActive s summary kept).store = s.store := rfl

/-! ## 2. 压缩：切点、原子工具批次、投影 -/

/-- 压缩时被保留的条目单元。`toolBatch ids` 同时代表这些 id 的调用与结果。 -/
inductive Step where
  | user (text : String)
  | assistant (text : String)
  | toolBatch (ids : List Nat)
  | summary (text : String)
  | branchSummary (text : String)
  deriving Repr, DecidableEq

structure Compaction where
  summary : String
  firstKept : Nat
  tokensBefore : Nat
  deriving Repr

/-- 压缩之后模型看到的条目：摘要 + 从 `firstKept` 起的保留项。 -/
def project (steps : List Step) (c : Option Compaction) : List Step :=
  match c with
  | none => steps
  | some c => Step.summary c.summary :: steps.drop c.firstKept

theorem no_compaction_identity (steps : List Step) : project steps none = steps := rfl

theorem compaction_summary_head (steps : List Step) (c : Compaction) :
    (project steps (some c)).head? = some (Step.summary c.summary) := rfl

theorem compaction_kept_eq (steps : List Step) (c : Compaction) :
    (project steps (some c)).drop 1 = steps.drop c.firstKept := by
  simp [project]

/-- 压缩不会拆开一个工具批次：被保留的批次一定是原始列表里的完整批次。 -/
theorem compaction_batch_whole (steps : List Step) (c : Compaction) (ids : List Nat)
    (h : Step.toolBatch ids ∈ project steps (some c)) :
    Step.toolBatch ids ∈ steps := by
  simp [project] at h
  exact List.mem_of_mem_drop h

/-- 压缩阈值：启用时，`context > window - reserve` 与触发压缩等价。 -/
def shouldCompact (enabled : Bool) (tokens window reserve : Nat) : Bool :=
  enabled && decide (tokens > window - reserve)

theorem shouldCompact_iff (tokens window reserve : Nat) :
    shouldCompact true tokens window reserve = true ↔ tokens > window - reserve := by
  simp [shouldCompact]

theorem shouldCompact_disabled (tokens window reserve : Nat) :
    shouldCompact false tokens window reserve = false := rfl

/-- 阈值驱动的压缩转移：仅当 `shouldCompact` 为真时才把活动分支替换为摘要 + 保留项。 -/
def compactIfNeeded (s : Session) (enabled : Bool) (tokens window reserve : Nat)
    (summary : Entry) (kept : List Entry) : Session :=
  if shouldCompact enabled tokens window reserve then compactActive s summary kept else s

/-- 当被替换后的分支与旧分支可区分时，压缩确实发生 iff `shouldCompact` 为真。 -/
theorem compactIfNeeded_iff {s : Session} {summary : Entry} {kept : List Entry}
    (hne : s.active ≠ summary :: kept) (enabled : Bool) (tokens window reserve : Nat) :
    compactIfNeeded s enabled tokens window reserve summary kept = compactActive s summary kept
      ↔ shouldCompact enabled tokens window reserve = true := by
  unfold compactIfNeeded
  cases h : shouldCompact enabled tokens window reserve with
  | true => simp
  | false =>
      simp only [compactActive, Bool.false_eq_true, iff_false]
      intro hEq
      exact hne (congrArg Session.active hEq)

/-- 是否压缩都不改变持久 store。 -/
theorem compactIfNeeded_preserves_store (s : Session) (enabled : Bool)
    (tokens window reserve : Nat) (summary : Entry) (kept : List Entry) :
    (compactIfNeeded s enabled tokens window reserve summary kept).store = s.store := by
  unfold compactIfNeeded
  split
  · exact compact_preserves_store s summary kept
  · rfl

/-! ## 3. Steering 与 follow-up 队列 -/

inductive Msg where
  | text (body : String)
  deriving Repr, DecidableEq

structure Queues where
  steering : List Msg := []
  followUp : List Msg := []
  deriving Repr

def total (q : Queues) : Nat := q.steering.length + q.followUp.length

inductive Delivery where
  | steer (m : Msg)
  | follow (m : Msg)
  | idle
  deriving Repr, DecidableEq

/-- 一个投递点：steering 总是先；只有没有工具工作且 steering 为空时才取 follow-up。 -/
def next (q : Queues) (toolWork : Bool) : Delivery × Queues :=
  match q.steering, toolWork with
  | m :: rest, _ => (Delivery.steer m, { q with steering := rest })
  | [], true => (Delivery.idle, q)
  | [], false =>
      match q.followUp with
      | m :: rest => (Delivery.follow m, { q with followUp := rest })
      | [] => (Delivery.idle, q)

/-- 只有 idle 状态才消费 follow-up，且此时 steering 必为空。 -/
theorem follow_requires_idle (q : Queues) (toolWork : Bool) (m : Msg) (q' : Queues)
    (h : next q toolWork = (Delivery.follow m, q')) :
    toolWork = false ∧ q.steering = [] := by
  cases hs : q.steering with
  | cons x xs => simp [next, hs] at h
  | nil =>
      cases toolWork with
      | false =>
          simp [next, hs] at h
          exact ⟨rfl, rfl⟩
      | true => simp [next, hs] at h

/-- 有工具工作时不会投递 follow-up。 -/
theorem no_follow_while_tools (q : Queues) (m : Msg) (q' : Queues)
    (h : next q true = (Delivery.follow m, q')) : False := by
  cases hs : q.steering with
  | cons x xs => simp [next, hs] at h
  | nil => simp [next, hs] at h

/-- steering 优先于 follow-up：只要 steering 非空，投递点一定先取它。 -/
theorem steering_takes_priority (rest followUp : List Msg) (m : Msg) (toolWork : Bool) :
    (next { steering := m :: rest, followUp := followUp } toolWork).1 = Delivery.steer m := by
  simp [next]

/-- 投递只会减少队列总量。 -/
theorem next_total_le (q : Queues) (toolWork : Bool) :
    total (next q toolWork).2 ≤ total q := by
  cases hs : q.steering with
  | cons x xs =>
      simp [next, hs, total]
  | nil =>
      cases toolWork with
      | true => simp [next, hs, total]
      | false =>
          cases hf : q.followUp with
          | cons m rest =>
              simp [next, hs, hf, total]
          | nil => simp [next, hs, hf, total]

/-- 中止把队列原样退回编辑器。 -/
def abort (q : Queues) : Queues := q

theorem abort_returns_queues (q : Queues) :
    (abort q).steering = q.steering ∧ (abort q).followUp = q.followUp := by
  simp [abort]

/-! ## 4. 系统提示词的 section 增量 -/

/-- 一个 section 映射；`none` 表示该 section 不存在。 -/
abbrev Sections := String → Option String

/-- `none` = 未变；`some none` = 删除；`some (some v)` = 设为 v。 -/
def diff (prev cur : Sections) : String → Option (Option String) :=
  fun k => if prev k = cur k then none else some (cur k)

def applyPatch (prev : Sections) (patch : String → Option (Option String)) : Sections :=
  fun k =>
    match patch k with
    | none => prev k
    | some v => v

/-- 应用 diff 的结果恰好是当前提示词。 -/
theorem apply_diff (prev cur : Sections) : applyPatch prev (diff prev cur) = cur := by
  funext k
  unfold applyPatch diff
  split <;> simp_all

/-- 没有变化时 patch 为空。 -/
theorem diff_self (s : Sections) : diff s s = fun _ => none := by
  funext k
  simp [diff]

/-- 空 patch 是恒等。 -/
theorem apply_noop (prev : Sections) : applyPatch prev (fun _ => none) = prev := by
  funext k
  simp [applyPatch]

/-- 声明给模型的工具 = 选中工具减去 hidden；hidden 永远不会被声明。 -/
def declared (selected hidden : List String) : List String :=
  selected.filter (fun t => decide (t ∉ hidden))

theorem hidden_not_declared (selected hidden : List String) (t : String)
    (ht : t ∈ hidden) : t ∉ declared selected hidden := by
  simp [declared, ht]

/-- 可见工具只来自声明集合。 -/
theorem declared_subset (selected hidden : List String) :
    ∀ t, t ∈ declared selected hidden → t ∈ selected := by
  intro t ht
  unfold declared at ht
  exact (List.mem_filter.mp ht).1

/-! ## 5. 信任门控与累计文件跟踪 -/

structure Resources where
  userContext : List String := []
  projectContext : List String := []
  projectSettings : List String := []
  deriving Repr

/-- 信任决定之后才加载项目上下文与项目设置。 -/
def loaded (trusted : Bool) (r : Resources) : List String :=
  r.userContext
    ++ (if trusted then r.projectContext ++ r.projectSettings else [])

theorem untrusted_withholds_project (r : Resources) (x : String)
    (h : x ∈ loaded false r) : x ∈ r.userContext := by
  simpa [loaded] using h

theorem trusted_loads_project_context (r : Resources) (x : String)
    (h : x ∈ r.projectContext) : x ∈ loaded true r := by
  simp [loaded, h]

/-- 文件操作跨压缩累计：旧的已跟踪文件不会消失。 -/
def track (seen : List String) (new : List String) : List String :=
  seen ++ new.filter (fun x => decide (x ∉ seen))

theorem track_keeps_old (seen new : List String) (x : String)
    (h : x ∈ seen) : x ∈ track seen new := by
  simp [track]
  exact Or.inl h

theorem track_adds_new (seen new : List String) (x : String)
    (h : x ∈ new) (hx : x ∉ seen) : x ∈ track seen new := by
  simp [track, hx, h]

/-! ## 6. 汇总 -/

/-- Pi 的核心不变量可以同时成立。 -/
theorem pi_invariants
    (s : Session) (hwf : s.WellFormed) (e : Entry) (hnext : nextParentOk s.active e)
    (b : List Entry) (hsub : ∀ z, z ∈ b → z ∈ s.store)
    (summary : Entry) (kept : List Entry)
    (enabled : Bool) (steps : List Step) (c : Compaction)
    (q : Queues) (tw : Bool)
    (tokens window reserve : Nat)
    (prev cur : Sections) (selected hidden : List String) (t : String)
    (r : Resources) (x : String) (seen ops : List String) (y : String) :
    (∀ z, z ∈ s.active → z ∈ (appendActive s e hnext).active) ∧
    (appendActive s e hnext).WellFormed ∧
    (switchActive s b hsub).store = s.store ∧
    (∀ z, z ∈ (switchActive s b hsub).active → z ∈ (switchActive s b hsub).store) ∧
    (compactActive s summary kept).store = s.store ∧
    (compactIfNeeded s enabled tokens window reserve summary kept).store = s.store ∧
    (project steps (some c)).drop 1 = steps.drop c.firstKept ∧
    (shouldCompact true tokens window reserve = true ↔ tokens > window - reserve) ∧
    (tw = false → q.steering = [] → q.followUp = [] → (next q tw).1 = Delivery.idle) ∧
    applyPatch prev (diff prev cur) = cur ∧
    (t ∈ hidden → t ∉ declared selected hidden) ∧
    (x ∈ r.projectContext → x ∈ loaded true r) ∧
    (y ∈ seen → y ∈ track seen ops) := by
  refine ⟨old_active_still_present s e hnext, appendActive_wellFormed s e hnext hwf,
          switch_preserves_store s b hsub, switch_active_subset_store s b hsub,
          compact_preserves_store s summary kept,
          compactIfNeeded_preserves_store s enabled tokens window reserve summary kept,
          compaction_kept_eq steps c, shouldCompact_iff tokens window reserve,
          ?_, apply_diff prev cur, hidden_not_declared selected hidden t,
          trusted_loads_project_context r x, track_keeps_old seen ops y⟩
  · intro htw hst hf
    subst htw
    simp [next, hst, hf]

end Pi
