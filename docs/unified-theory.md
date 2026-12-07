# 统一理论的语义层：trace、refinement、invariant、liveness

## 0. 为什么还需要这一层

`Harness/Unified.lean` 给出：

```lean
structure System (S C Cmd Cap) where
  view, policy, current, guard, step, commit, halt
```

但这只是**接口形状**。如果没有语义，几乎任何带 `Option` 的转移系统都能塞进来，统一就会变成“字段统一”。

`Harness/Calculus.lean` 补四件事：

1. **Trace 语义**：一次运行产生什么命令序列；
2. **Refinement**：实现何时细化规范；
3. **Invariant**：所有可达状态保持的性质；
4. **Liveness 骨架**：`Eventually` / `Always` / `LeadsTo`。

## 1. Trace

```lean
inductive Trace (m : System S C Cmd Cap) : S → List Cmd → S → Prop where
  | nil (s) : Trace m s [] s
  | step : m.tick s = some (s', c) → m.halt s' c = false →
           Trace m s' rest s'' → Trace m s (c :: rest) s''
  | halt : m.tick s = some (s', c) → m.halt s' c = true →
           Trace m s [c] s'
```

`Traces m s tr` 表示从 `s` 出发存在一条以 `tr` 为命令序列的 trace。

## 2. Refinement

```lean
def RefinesFrom (impl spec : System S C Cmd Cap) (s_impl s_spec : S) : Prop :=
  ∀ tr, Traces impl s_impl tr → Traces spec s_spec tr

def Refines (impl spec : System S C Cmd Cap) (s : S) : Prop :=
  RefinesFrom impl spec s s
```

即：实现允许的每条可观察命令序列，规范也允许。

已证：

- `refines_refl`
- `refines_trans`

这是行为层的细化，不是 `run` 相等；后者太强。

## 3. Bisimulation

```lean
def Bisim (m₁ m₂ : System S C Cmd Cap) (R : S → S → Prop) : Prop := ...
```

要求：

- 两边 tick 是否 stuck 一致；
- 左边每条 tick 都能被右边同命令匹配；
- 右边每条 tick 都能被左边同命令匹配；
- halt 结果一致；
- 后继状态满足 `R`。

已证：

- `Bisim.refl`
- `Bisim.trace_left`：左侧 trace 可被右侧逐步模拟；
- `Bisim.trans`：bisimulation 对关系复合封闭；
- `bisim_refines_both`：bisimulation 给出双向 `RefinesFrom`。

所以 bisimulation 已经不只是定义，而是能推出 trace 包含。

## 4. Invariant

```lean
def Invariant (m : System S C Cmd Cap) (P : S → Prop) : Prop :=
  ∀ n s, P s → P (m.run n s)
```

如果单步保持：

```lean
def StepPreserves (m) (P) : Prop :=
  ∀ s s' c, m.tick s = some (s', c) → P s → P s'
```

则：

```lean
theorem invariant_of_step_preserves :
  StepPreserves m P → Invariant m P
```

证明按 fuel 归纳，`tick = none` 时状态不变，`halt = true` 时用单步保持，否则递归。

这条定理让业务状态机、插件生命周期、board 都能用同一个不变量模式，而不是每个模块重写。

## 5. Liveness 骨架

```lean
def Eventually (m) (s) (P) : Prop := ∃ n, P (m.run n s)
def Always (m) (s) (P) : Prop := ∀ n, P (m.run n s)
def LeadsTo (m) (s) (P Q) : Prop :=
  ∀ n, P (m.run n s) → ∃ k, Q (m.run (n + k) s)
```

已证：

- `Eventually.mono`
- `Always.mono`
- `LeadsTo.trans`

这些是最小骨架；公平性/对抗性 scheduler 下的活性仍需更强的 `Fair` 假设。

## 6. CapabilityOrder

```lean
structure CapabilityOrder (Cap) where
  le : Cap → Cap → Prop
  refl : ...
  trans : ...
```

已证 `le_refl`、`le_trans`；`Attenuates` 与 `attenuates_trans` 表示子能力不得超过父能力。它是能力衰减的抽象偏序；具体系统可以实例化为：

- grant 子集；
- epoch/token 的单调；
- scope 的包含；
- capacity 槽位的从属关系。


## 7. 组合：lockstep product

`Harness/Composition.lean` 先补一个最小组合算子：

```lean
def product (m₁ : System S₁ C₁ Cmd₁ Cap₁)
            (m₂ : System S₂ C₂ Cmd₂ Cap₂) :
    System (S₁ × S₂) (C₁ × C₂) (Cmd₁ × Cmd₂) (Cap₁ × Cap₂)
```

规则：

- 两侧都 `step` 成功，product 才成功；
- 命令、能力、后继状态成对组合；
- `halt` 取两侧 conjunction；
- `step_guard` 由两侧 `step_guard` 合成。

已证：

- `productStep_guard`：product step 成功 ⇒ 两侧 guard 都成立；
- `product_halt`：halt 是两侧 disjunction，任一侧 halt 则 product 停止。

这是同步组合；异步 interleaving 还需要 scheduler/公平性。

## 8. 持久化：replay

`Harness/Persistence.lean` 把状态机的事实来源压成：

```lean
structure EventLog (S E) where
  initial : S
  apply : S → E → S
  events : List E

def replay (l) := l.events.foldl l.apply l.initial
```

已证：

- `replay_append`：追加事件后再 replay = 从当前 replay 继续 foldl；
- `replay_cons`：单事件 cons 的展开；
- `replay_snapshot`：从快照前缀状态继续 replay 剩余事件，等于从头 replay 全量；
- `replay_compact`：把前缀 replay 成新 initial 后，replay 结果不变。

这是事件溯源的最小代数；快照/压缩/恢复仍需在其上继续定义。


## 9. 异步交错

`Harness/Async.lean` 把 `System` 扩展成多组件：

```lean
structure AsyncSystem (S C Cmd Cap) where
  comp : Nat → Option (System S C Cmd Cap)
```

状态是 `Nat → S`；调度器选一个组件走一步，其他组件不动。

```lean
def AsyncSystem.step (a) (s) (i) : Option (AState S)
```

已证：

- `step_other`：推进 `i` 不改变 `j ≠ i` 的状态；
- `run_untouched`：调度从未出现 `i`，则 `i` 的状态完全不变（非干扰）；
- `InfinitelyOften`：公平调度定义；
- `fair_schedule_reaches`：若 `i` 持续 enabled 且调度无限频繁地选中 `i`，则某一步确实执行 `i`；
- `cancel_self_comp` / `cancelled_step_none`：取消后的组件不再被调度；
- `cancel_step_other`：取消 `j` 不影响 `i ≠ j` 的 step；
- `cancel_or_step`：cancel 与 step 竞争只有两种线性化结果；
- `StrongFair` / `strong_fair_selected`：强公平选择定义；
- `strong_fair_eventually_steps`：强公平 + 无限 enabled + 选中时 enabled ⇒ 某一步真正执行；
- `timeout_step_none`：超时等价于取消；
- `WaitGraph.ranked_no_cycle`：有序 wait-for graph 无环；
- `AsyncBisim` / `AsyncBisim.refl` / `AsyncBisim.step_preserves` /
  `AsyncBisim.runN`：逐组件异步 bisimulation 定义、自反性、单步保持和按同一调度执行的关系保持；
- `AsyncBisimCmd`：命令敏感异步 bisimulation 定义；
- `round_robin_infinite`：round-robin 选择器无限次选中每个组件。

共享状态的并行分支用 `SharedAsyncSystem`：

```lean
structure SharedAsyncSystem (G L C Cmd Cap) where
  comp : Nat → Option (System (G × L) C Cmd Cap)

structure SharedState (G L) where
  shared : G
  localState : Nat → L
```

- `stepWith`：用外部命令推进组件 `i`，提交后写回共享 `G` 和 `i` 的本地状态；
- `stepWith_local_other`：推进 `i` 不改变 `j ≠ i` 的本地状态；
- `runWith_local_untouched`：没有被调度到的组件，本地状态不变；
- `stepWith_guard`：成功一步蕴含组件的 `guard`。

LoopForge 的 `LoopForgeScheduler.lean` 用这个结构组合节点分支，并证明
`runStep_status_other` / `runSchedule_status_untouched` / `runSchedule_wf`。

这是异步交错的最小语义；真实线程、取消竞态、概率调度仍不在模型内。

## 10. Workflow-as-data 与外部恢复

`System` 假设转移关系固定、运行由 fuel 驱动。编排系统还需要两类语义：

1. **workflow-as-data**：运行状态携带冻结的定义 `D`，转移由 `D` 参数化；
2. **外部恢复**：human gate/外部事件在 `waiting` 状态唤醒系统。

`Harness/WorkflowSystem.lean` 给出扩展：

```lean
structure WorkflowSystem (D S C Cmd Cap) where
  definition : S → D
  system     : D → System S C Cmd Cap
  waiting    : S → Prop
  resume     : S → Cmd → Option (S × Cap)
  step_definition   : ...
  commit_definition : ...
  resume_definition : ...
  resume_guard      : ...
```

- `toSystem`：投影回统一 `System`，上下文变为 `D × C`；
- `runWith`：外部命令序列驱动；`waiting` 时走 `resume`，否则走显式
  `step`/`commit`/`halt`；
- `runWith_definition`：整条外部命令序列保持冻结的 workflow 定义；
- `resume_only_waiting`：恢复只在 `waiting` 时发生。

shared workspace 与 artifact 仍在 `S` 内；具体实例证明 frame 律。例如
`ThirdPartyAnalysis/Orchestration/LoopForgeSystem.lean` 的
`reject_preserves_workspace` / `retry_preserves_workspace` 证明返工与重跑
不会撤销 workspace 中已写入的文件。

## 11. 当前边界

- Trace 只记录命令，不记录完整事件/时间；`Trace.actionLog_eq` 已把 trace 命令序列接回 `actionLog`。
- Bisimulation 已补 trace 保持与传递性，但异步组合下的 bisimulation 保持未证；
- `Eventually` 只有基本骨架；强/弱公平下的完整 liveness 未证；
- 有异步交错模型，但没有真实线程、取消竞态、概率调度；
- 有 `run_untouched` / `run_untouched_set` 调度级非干扰，并有 `Harness/Security.lean` 的 low/high scope 非干扰与动态标签（`DynamicScopedSystem`、`DynamicRun`）；仍没有信息流与隐通道模型；
- 没有实现级 refinement（Rust/TS 到 Lean）。
- `WorkflowSystem` 已建模 workflow-as-data 与外部恢复，但没有通用的 shared-workspace
  effect/frame 类型；`AsyncSystem` 仍假设组件状态独立。

## 12. 下一步

1. 异步组合下的 bisimulation 保持；
2. `Fair` + `LeadsTo` 的强/弱公平版本；
3. serial / supervise / cancellation / race；
4. 完整 noninterference 与 capability sandbox；
5. 压缩与崩溃恢复的 replay refinement；
6. workflow 版本之间的 refinement 与 shared workspace 的 effect 代数。
