/-!
# FreeHand 的设计思想：一个可机器检查的形式化

这份文件把 FreeHand 的四个核心主张写成 Lean 4 的定义与定理：

1. **上下文主权**：框架发送的上下文 = 模型编辑后的文件 + 本轮保存之后的尾部；
   模型删除内容只会让 token 数不增。
2. **预算健全**：轮次/成本上限一旦触发，循环状态变为停止；成本单调不减。
3. **终止**：不带工具调用的回复使本轮结束；后续回复不再被消费。
4. **最小注入**：所有可选功能关闭时，系统提示词就是基础提示词本身；
   compaction 默认关闭时是恒等；未信任目录的项目指令不会进入上下文。

不进入定理的部分（诚实边界）：
* 「一个 bash 工具足够」依赖 shell 的计算完备性，这是可计算性假设，不是本文件的定理。
* 「Bitter Lesson 让前沿模型受益」是经验结论，无法由形式化证明。
-/

namespace FreeHand

/-! ## 1. Transcript、token 与模型拥有的上下文 -/

/-- transcript 的一项。角色与运行时 provider 无关的表示一致。 -/
inductive Item where
  | user (text : String)
  | assistant (text : String)
  | toolCall (id : Nat) (cmd : String)
  | toolResult (id : Nat) (out : String)
  | note (text : String)
  deriving Repr, DecidableEq

abbrev Transcript := List Item

/-- 一项的字符数，作为 token 数的替身。 -/
def Item.size : Item → Nat
  | .user s => s.length + 1
  | .assistant s => s.length + 1
  | .toolCall _ s => s.length + 9
  | .toolResult _ s => s.length + 9
  | .note s => s.length + 9

def tokens : Transcript → Nat
  | [] => 0
  | x :: xs => x.size + tokens xs

@[simp] theorem tokens_nil : tokens [] = 0 := rfl

@[simp] theorem tokens_cons (x : Item) (xs : Transcript) :
    tokens (x :: xs) = x.size + tokens xs := rfl

theorem tokens_append (a b : Transcript) : tokens (a ++ b) = tokens a + tokens b := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

/-- 模型编辑之后的真实上下文：编辑文件在前，框架在本轮保存之后追加的尾部在后。 -/
def applyEdit (model tail : Transcript) : Transcript := model ++ tail

/-- 模型写进 `transcript.json` 的内容原样位于发送上下文的前缀：框架没有替换它。 -/
theorem applyEdit_take (model tail : Transcript) :
    (applyEdit model tail).take model.length = model := by
  simp [applyEdit]

/-- 框架只追加自己在本轮产生的尾部，不丢、不重排。 -/
theorem applyEdit_drop (model tail : Transcript) :
    (applyEdit model tail).drop model.length = tail := by
  simp [applyEdit]

theorem applyEdit_length (model tail : Transcript) :
    (applyEdit model tail).length = model.length + tail.length := by
  simp [applyEdit]

/-- 「删除、缩短或重组」的抽象：`Prune xs ys` 表示 `ys` 由 `xs` 删除若干项得到。 -/
inductive Prune : Transcript → Transcript → Prop where
  | nil : Prune [] []
  | keep {x : Item} {xs ys : Transcript} : Prune xs ys → Prune (x :: xs) (x :: ys)
  | drop {x : Item} {xs ys : Transcript} : Prune xs ys → Prune (x :: xs) ys

/-- 模型裁剪上下文不会增加 token 数。 -/
theorem tokens_prune_le {xs ys : Transcript} (h : Prune xs ys) : tokens ys ≤ tokens xs := by
  induction h with
  | nil => simp
  | keep _ ih => simp; omega
  | drop _ ih => simp; omega

/-! ## 2. 运行时配置、状态与计量 -/

structure Config where
  maxTurns : Nat := 1000
  maxCost : Option Nat := none
  callPrice : Nat := 1
  toolPrice : Nat := 1
  deriving Repr

/-- 运行状态。只有 `step` 实际会产生的状态才在这里：
    `running`、正常结束的 `done`、两种预算停止态。 -/
inductive Status where
  | running
  | done
  | stoppedMaxTurns
  | stoppedMaxCost
  deriving Repr, DecidableEq

structure State where
  items : Transcript := []
  turn : Nat := 0
  cost : Nat := 0
  status : Status := .running
  startTurn : Nat := 0
  deriving Repr

/-- 每轮追加的 meter 行。 -/
structure Meter where
  turn : Nat
  contextTokens : Nat
  cost : Nat
  elapsed : Nat
  deriving Repr

def meterOf (s : State) (elapsed : Nat) : Meter :=
  { turn := s.turn, contextTokens := tokens s.items, cost := s.cost, elapsed := elapsed }

def Meter.render (m : Meter) : Item :=
  .note ("[harness] turn " ++ toString m.turn ++ " | context " ++ toString m.contextTokens
    ++ " tokens | $" ++ toString m.cost ++ " | " ++ toString m.elapsed ++ " min elapsed")

/-- meter 精确记录了它被生成时状态的轮次、上下文大小与成本。 -/
theorem meter_fields (s : State) (elapsed : Nat) :
    (meterOf s elapsed).turn = s.turn ∧
    (meterOf s elapsed).contextTokens = tokens s.items ∧
    (meterOf s elapsed).cost = s.cost := by
  simp [meterOf]

/-- 模型的一次回复。 -/
structure Reply where
  calls : List String := []
  text : String := ""
  incomplete : Bool := false
  deriving Repr

def overTurns (cfg : Config) (s : State) : Bool :=
  decide (cfg.maxTurns ≤ s.turn - s.startTurn)

def overCost (cfg : Config) (s : State) : Bool :=
  match cfg.maxCost with
  | none => false
  | some m => decide (m ≤ s.cost)

/-- 工具的效果；形式化里不重要，只用来生成结果项。 -/
def toolOut (cmd : String) : String := "out:" ++ cmd

/-- 模型调用计费之后、工具结果写入之前的状态：meter 的数值取自此状态。 -/
def afterModel (cfg : Config) (s : State) (r : Reply) : State :=
  { s with
      turn := s.turn + 1
      cost := s.cost + cfg.callPrice + cfg.toolPrice * r.calls.length }

/-- 一次模型调用之后的记录：轮次+1，成本累加，工具调用与结果入 transcript，最后写 meter。 -/
def record (cfg : Config) (elapsed : Nat) (s : State) (r : Reply) : State :=
  let s' : State := afterModel cfg s r
  let calls := r.calls.map (fun c => Item.toolCall s'.turn c)
  let results := r.calls.map (fun c => Item.toolResult s'.turn (toolOut c))
  let meter := Meter.render (meterOf s' elapsed)
  { s' with
      items := s.items ++ calls ++ results ++ [meter]
      status := if r.calls = [] ∧ r.incomplete = false then .done else .running }

@[simp] theorem record_turn (cfg : Config) (elapsed : Nat) (s : State) (r : Reply) :
    (record cfg elapsed s r).turn = s.turn + 1 := rfl

@[simp] theorem record_cost (cfg : Config) (elapsed : Nat) (s : State) (r : Reply) :
    (record cfg elapsed s r).cost = s.cost + cfg.callPrice + cfg.toolPrice * r.calls.length := rfl

@[simp] theorem record_status (cfg : Config) (elapsed : Nat) (s : State) (r : Reply) :
    (record cfg elapsed s r).status =
      (if r.calls = [] ∧ r.incomplete = false then .done else .running) := rfl

/-- 循环的一步。顺序对应 `run_turn`：已停止则不动；轮次预算；成本预算；否则记录。 -/
def step (cfg : Config) (elapsed : Nat) (s : State) (r : Reply) : State :=
  if s.status ≠ .running then s
  else if overTurns cfg s then { s with status := .stoppedMaxTurns }
  else if overCost cfg s then { s with status := .stoppedMaxCost }
  else record cfg elapsed s r

/-! ## 3. 循环的终止与预算 -/

/-- 停止状态是吸收态：之后的回复不再改变会话。 -/
theorem step_halted {cfg : Config} {elapsed : Nat} {s : State} {r : Reply}
    (h : s.status ≠ .running) : step cfg elapsed s r = s := by
  simp [step, h]

/-- 轮次预算触发时，整个状态原地改变状态位。 -/
theorem step_over_turns_eq {cfg : Config} {elapsed : Nat} {s : State} {r : Reply}
    (h : s.status = .running) (ht : overTurns cfg s = true) :
    step cfg elapsed s r = { s with status := .stoppedMaxTurns } := by
  simp [step, h, ht]

/-- 轮次预算触发。 -/
theorem step_stops_over_turns {cfg : Config} {elapsed : Nat} {s : State} {r : Reply}
    (h : s.status = .running) (ht : overTurns cfg s = true) :
    (step cfg elapsed s r).status = .stoppedMaxTurns := by
  rw [step_over_turns_eq h ht]

/-- 成本预算触发时，整个状态原地改变状态位。 -/
theorem step_over_cost_eq {cfg : Config} {elapsed : Nat} {s : State} {r : Reply}
    (h : s.status = .running) (ht : overTurns cfg s = false) (hc : overCost cfg s = true) :
    step cfg elapsed s r = { s with status := .stoppedMaxCost } := by
  simp [step, h, ht, hc]

/-- 成本预算触发（在轮次预算未触发的前提下）。 -/
theorem step_stops_over_cost {cfg : Config} {elapsed : Nat} {s : State} {r : Reply}
    (h : s.status = .running) (ht : overTurns cfg s = false) (hc : overCost cfg s = true) :
    (step cfg elapsed s r).status = .stoppedMaxCost := by
  rw [step_over_cost_eq h ht hc]

/-- 预算都未触发时，一步就是一次记录。 -/
theorem step_record {cfg : Config} {elapsed : Nat} {s : State} {r : Reply}
    (h : s.status = .running) (ht : overTurns cfg s = false) (hc : overCost cfg s = false) :
    step cfg elapsed s r = record cfg elapsed s r := by
  simp [step, h, ht, hc]

/-- 成本单调不减。 -/
theorem step_cost_ge (cfg : Config) (elapsed : Nat) (s : State) (r : Reply) :
    s.cost ≤ (step cfg elapsed s r).cost := by
  by_cases h : s.status = .running
  · cases ht : overTurns cfg s with
    | true => rw [step_over_turns_eq h ht]; simp
    | false =>
        cases hc : overCost cfg s with
        | true => rw [step_over_cost_eq h ht hc]; simp
        | false =>
            rw [step_record h ht hc]
            simp [record, afterModel]
            omega
  · rw [step_halted h]; simp

/-- 轮次单调不减。 -/
theorem step_turn_ge (cfg : Config) (elapsed : Nat) (s : State) (r : Reply) :
    s.turn ≤ (step cfg elapsed s r).turn := by
  by_cases h : s.status = .running
  · cases ht : overTurns cfg s with
    | true => rw [step_over_turns_eq h ht]; simp
    | false =>
        cases hc : overCost cfg s with
        | true => rw [step_over_cost_eq h ht hc]; simp
        | false =>
            rw [step_record h ht hc]
            simp [record, afterModel]
  · rw [step_halted h]; simp

/-- 一步最多增加一轮。 -/
theorem step_turn_le (cfg : Config) (elapsed : Nat) (s : State) (r : Reply) :
    (step cfg elapsed s r).turn ≤ s.turn + 1 := by
  by_cases h : s.status = .running
  · cases ht : overTurns cfg s with
    | true => rw [step_over_turns_eq h ht]; simp
    | false =>
        cases hc : overCost cfg s with
        | true => rw [step_over_cost_eq h ht hc]; simp
        | false =>
            rw [step_record h ht hc]
            simp [record, afterModel]
  · rw [step_halted h]; simp

/-- 每次实际发出请求，meter 行一定会出现在 transcript 里。 -/
theorem step_meter_mem (cfg : Config) (elapsed : Nat) (s : State) (r : Reply)
    (h : s.status = .running) (ht : overTurns cfg s = false) (hc : overCost cfg s = false) :
    Meter.render (meterOf (afterModel cfg s r) elapsed) ∈ (step cfg elapsed s r).items := by
  rw [step_record h ht hc]
  simp [record, List.mem_append]

/-- 不带工具调用且未截断的回复结束本轮。 -/
theorem step_done {cfg : Config} {elapsed : Nat} {s : State} {r : Reply}
    (h : s.status = .running) (ht : overTurns cfg s = false) (hc : overCost cfg s = false)
    (hn : r.calls = []) (hi : r.incomplete = false) :
    (step cfg elapsed s r).status = .done := by
  rw [step_record h ht hc]
  simp [record, hn, hi]

/-- 用 fuel 建模的循环。`run n s rs` 最多消费 `n` 条回复。 -/
def run (cfg : Config) (elapsed : Nat) : Nat → State → List Reply → State
  | 0, s, _ => s
  | _, s, [] => s
  | n + 1, s, r :: rs =>
      let s' := step cfg elapsed s r
      if s'.status = .running then run cfg elapsed n s' rs else s'

/-- 一旦某一步进入非运行状态，后续回复被丢弃。 -/
theorem run_stops (cfg : Config) (elapsed : Nat) (n : Nat) (s : State) (r : Reply) (rs : List Reply)
    (h : (step cfg elapsed s r).status ≠ .running) :
    run cfg elapsed (n + 1) s (r :: rs) = step cfg elapsed s r := by
  simp [run, h]

/-- 已在停止状态的会话不会被继续运行。 -/
theorem run_halted {cfg : Config} {elapsed : Nat} {s : State} {rs : List Reply}
    (h : s.status ≠ .running) : ∀ n, run cfg elapsed n s rs = s := by
  intro n
  cases n with
  | zero => rfl
  | succ n =>
      cases rs with
      | nil => rfl
      | cons r rs =>
          simp only [run]
          rw [step_halted h]
          simp [h]

/-- fuel 给出轮次上界：一次运行最多推进 `n` 轮。 -/
theorem run_turn_le (cfg : Config) (elapsed : Nat) (n : Nat) :
    ∀ (s : State) (rs : List Reply), (run cfg elapsed n s rs).turn ≤ s.turn + n
  | s, [] => by cases n <;> simp [run]
  | s, r :: rs => by
      cases n with
      | zero => simp [run]
      | succ n =>
          simp only [run]
          split
          · have h1 := step_turn_le cfg elapsed s r
            have h2 := run_turn_le cfg elapsed n (step cfg elapsed s r) rs
            omega
          · have h1 := step_turn_le cfg elapsed s r
            omega

/-- fuel 给出成本下界保持：运行不会让成本倒退。 -/
theorem run_cost_ge (cfg : Config) (elapsed : Nat) (n : Nat) :
    ∀ (s : State) (rs : List Reply), s.cost ≤ (run cfg elapsed n s rs).cost
  | s, [] => by cases n <;> simp [run]
  | s, r :: rs => by
      cases n with
      | zero => simp [run]
      | succ n =>
          simp only [run]
          split
          · have h1 := step_cost_ge cfg elapsed s r
            have h2 := run_cost_ge cfg elapsed n (step cfg elapsed s r) rs
            omega
          · exact step_cost_ge cfg elapsed s r

/-! ## 4. 最小注入：提示词、compaction、信任门控 -/

structure PromptOptions where
  interactive : Bool := false
  web : Bool := false
  progress : Bool := false
  deriving Repr

/-- 系统提示词 = 基础 prompt + 按开关追加的段落。没有别的规则注入。 -/
def buildPrompt (base interactiveNote displayNote progressNote : String)
    (o : PromptOptions) : String :=
  base
    ++ (if o.web then displayNote else "")
    ++ (if o.interactive then interactiveNote else "")
    ++ (if o.progress then progressNote else "")

/-- 所有可选功能关闭时，系统提示词就是基础提示词。 -/
theorem no_options_no_extra_prompt (base interactiveNote displayNote progressNote : String) :
    buildPrompt base interactiveNote displayNote progressNote {} = base := by
  simp [buildPrompt]

/-- 自动压缩配置。`threshold = none` 表示开启后无条件压缩；
    `threshold = some n` 表示只有上下文 token 数超过 `n` 时才压缩。 -/
structure CompactionConfig where
  enabled : Bool := false
  threshold : Option Nat := none
  deriving Repr

/-- 自动压缩：关闭时恒等；开启且设了阈值时，仅在 `tokens t > n` 后压缩为空。 -/
def compact (c : CompactionConfig) (t : Transcript) : Transcript :=
  if c.enabled then
    match c.threshold with
    | none => []
    | some n => if tokens t > n then [] else t
  else t

/-- 默认配置下自己的上下文不会被框架压缩。 -/
theorem default_compaction_identity (t : Transcript) :
    compact ({} : CompactionConfig) t = t := by
  simp [compact]

/-- 开启且无阈值时压缩为空。 -/
theorem compaction_enabled_no_threshold (t : Transcript) :
    compact { enabled := true, threshold := none } t = [] := by
  simp [compact]

/-- 未超过阈值时，即使开启压缩也不改变上下文。 -/
theorem compaction_below_threshold (t : Transcript) (n : Nat) (h : ¬ tokens t > n) :
    compact { enabled := true, threshold := some n } t = t := by
  simp [compact, h]

structure Context where
  userInstructions : Transcript := []
  projectInstructions : Transcript := []
  skills : Transcript := []
  mcp : Transcript := []
  deriving Repr

/-- 首条消息里的 `<context>` 块：个人指令恒在；项目指令与 skills 受信任门控。 -/
def contextBlock (trusted : Bool) (c : Context) : Transcript :=
  c.userInstructions
    ++ (if trusted then c.projectInstructions ++ c.skills else [])
    ++ c.mcp

/-- 未信任目录：上下文里只可能有个人的 AGENTS.md 与 MCP 列表。 -/
theorem untrusted_excludes_project (c : Context) :
    ∀ x, x ∈ contextBlock false c →
      x ∈ c.userInstructions ∨ x ∈ c.mcp := by
  intro x hx
  simpa [contextBlock] using hx

/-- 信任目录：项目指令与 skills 都进入上下文。 -/
theorem trusted_includes_project (c : Context) :
    contextBlock true c =
      c.userInstructions ++ (c.projectInstructions ++ c.skills) ++ c.mcp := by
  simp [contextBlock]

/-! ## 5. 设计主张的汇总 -/

/-- 四条可证明的主张同时成立：
    (a) 成本单调；(b) 停止吸收；(c) 无工具回复终止；
    (d) 裁剪不增 token；(e) 关闭可选功能时无额外提示词。 -/
theorem freehand_invariants
    (cfg : Config) (elapsed : Nat) (s : State) (r : Reply) (edited : Transcript)
    (h : s.status = .running) (ht : overTurns cfg s = false) (hc : overCost cfg s = false)
    (prune : Prune s.items edited) :
    s.cost ≤ (step cfg elapsed s r).cost ∧
    (∀ n rs, run cfg elapsed n { s with status := .done } rs = { s with status := .done }) ∧
    (r.calls = [] → r.incomplete = false → (step cfg elapsed s r).status = .done) ∧
    tokens edited ≤ tokens s.items ∧
    (∀ base i d p, buildPrompt base i d p {} = base) := by
  refine ⟨step_cost_ge cfg elapsed s r, ?_, ?_, ?_, ?_⟩
  · intro n rs
    exact run_halted (by simp) n
  · intro hn hi
    exact step_done h ht hc hn hi
  · exact tokens_prune_le prune
  · intro base i d p
    exact no_options_no_extra_prompt base i d p

end FreeHand
