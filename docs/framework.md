# Agent Harness 框架总纲

## 0. 这份文档回答什么

调研的七个 harness 各自强调不同的东西：

- FreeHand：把决定交给模型，上下文由模型自己编辑。
- Pi：极简、可扩展的 harness，会话是树，上下文是活动分支投影。
- DeepSeek Harness：everything is a plugin，事件日志是唯一事实来源。
- Codex：模型提出动作，harness 用 execpolicy + sandbox + approval 裁决。
- ZCode：per-invocation 的 Bash 权限、异步 permission broker、plan mode。
- goose：oi-kit 状态机 + MCP extensions + auto/approve/smart_approve permission 模式。
- Harness²：递归 harness 优化，Propose–Probe–Compose + 持久 improvement harness。
- Orca / Multica / Paperclip / T3 Code / DeerFlow / LoopForge：agent 编排系统——Run/Task/Dispatch、
  issue/squad、org chart/lease、thread/subagent、LOOP DAG。

它们不是十三个互不相干的实现。前七个是**单 agent / meta harness 执行框架**，后六个是**多 agent/任务编排系统**；
把它们放在一起，可以看到同一个反馈回路与同一组调度判定在十三个系统里的参数选择。
本文给出共同框架，以及每个组件在 Lean 中证明的定律；编排层的细节另见
[OVERVIEW.md](../ThirdPartyAnalysis/Orchestration/OVERVIEW.md)，统一视角下的横向评价见
[unified-evaluation.md](unified-evaluation.md)。

框架不声称「所有系统都一样」。它声称：**每个系统都可以通过七个执行接口或八个编排接口
接入同一个契约，并保留自己最关键的领域不变量**；第 4 节进一步把这些接口收束成
同一个 `System`。

---

## 1. 基本回路

一个 harness 可以写成：

$$
s_{n+1} = \delta\bigl(s_n,\ \pi(\mathrm{get}(\mathrm{adopt}(s_n)))\bigr)
$$

- `S`：状态，harness 的事实来源。
- `C`：模型可见上下文。
- `A`：模型可发出的动作。
- `adopt : S → S`：把外部（模型可写介质、持久化、另一进程）的变化并回状态。
- `get : S → C`：投影。
- `π : C → A`：策略，通常是模型。
- `δ : S × A → S`：执行动作并更新状态。
- `halt : S × A → Bool`：终止。

Lean 中对应 `Harness.Machine`：

```lean
structure Machine (S C A : Type) where
  view : S → C
  adopt : S → S
  policy : C → A
  step : S → A → S
  halt : S → A → Bool
```

回路：

```lean
def Machine.tick (m) (s) : S × A :=
  let s := m.adopt s
  let a := m.policy (m.view s)
  (m.step s a, a)

def Machine.run (m) : Nat → S → S
  | 0, s => s
  | n+1, s =>
      let p := m.tick s
      if m.halt p.1 p.2 then p.1 else m.run n p.1
```

已证明：

- `Machine.run_zero`
- `Machine.run_succ`
- `Machine.run_halted`：一步 halt 后，后续 fuel 不再改变状态。

这个回路只描述「什么时候算完」。它不规定上下文归谁、历史是否可变、动作如何被批准——
这些由下面七个执行组件分别承担；插件 effect 的统一恢复语义见 2.8；多 agent/多任务如何调度，见第 3 节的编排层。

---

## 2. 七个执行组件与插件框架

### 2.1 Lens：上下文所有权

```lean
structure Lens (S C : Type) where
  get : S → C
  put : S → C → S
  get_put : ∀ s c, get (put s c) = c
  put_get : ∀ s, put s (get s) = s
```

两条定律：

- 写入的值就是下一次读到的值。
- 把读到的值原样写回不改变状态。

**所有权差异不改变 lens 律，只改变谁有权调用 `put`：**

- FreeHand：模型通过写 `transcript.json` 间接拥有 `put`。
- Pi：只有 harness 的 compaction/branch 操作调用 `put`；模型只有 `get`。
- DSH：`put` 只能通过「被记录的 event」发生；任意改写不是合法状态转移。

Lens 律本身很弱，但它把「上下文是状态的一个视图」这件事固定下来；其余定律都建立在
这个视图之上。

### 2.2 Machine：回路与终止

上面已给出。关键定理是 `run_halted`：一旦当前 tick 的 `halt` 为真，额外 fuel 不会
改变状态。这是所有「停止是吸收态」证明的共同形式。

### 2.3 MonotoneStep：轮次与成本

```lean
structure MonotoneStep (S A : Type) where
  step : S → A → S
  turn : S → Nat
  cost : S → Nat
  turn_mono : ∀ s a, turn s ≤ turn (step s a)
  turn_le : ∀ s a, turn (step s a) ≤ turn s + 1
  cost_mono : ∀ s a, cost s ≤ cost (step s a)
```

证明：

- `run_turn_le`：`n` 步后 `turn ≤ turn s + n`。
- `run_cost_ge`：成本不会倒退。

`turn_le` 是上界所需的关键假设；只有 `turn_mono` 不足以证明 fuel 上界（每步可能跳多轮）。

### 2.4 LogAlgebra：事件日志投影

```lean
structure LogAlgebra (E M : Type) where
  toMsg : E → Option M
  derive : List E → List M
  derive_nil : derive [] = []
  derive_none : ∀ e es, toMsg e = none → derive (e :: es) = derive es
  derive_some : ∀ e es m, toMsg e = some m → derive (e :: es) = m :: derive es
```

已证明：

- `derive_append`：投影对追加同态。
- `derive_invisible`：不可见事件不改变历史。
- `derive_visible`：可见事件恰好在尾部追加一条消息。
- `derive_witness`：**model-visible means logged**——投影里的每条消息都有日志事件作为见证。
- `derive_projected`：压缩投影 = 被记录的摘要消息 + 保留段的投影。

这是 DSH 的核心；Pi 的树投影和 FreeHand 的可编辑 transcript 可以看作不同的 `derive`
实现，但只有 DSH 把「每条可见消息都有日志见证」作为硬约束。

### 2.5 RegistryAlgebra：可逆插件

```lean
structure RegistryAlgebra (R : Type) where
  owner : R → Nat
  mount : List R → List R → List R
  unmount : Nat → List R → List R
  mount_append : ...
  unmount_append : ...
  unmount_clean : ...
  lifo : ...
```

`lifo` 说：先挂 p、再挂 q，然后按 q、p 的顺序卸载，回到挂载前的 base。

这是 DSH/Cordis 的核心：注册是 effect，卸载只回收自己的那层，插件之间不互相污染。

### 2.6 GateAlgebra：执行门控

```lean
structure GateAlgebra (C B I : Type) where
  deny : C
  ask : C
  brokerDeny : B
  modify : I → B
  run : C → Option B → I → Execution I
  deny_no_exec : ...
  ask_none_no_exec : ...
  broker_deny_no_exec : ...
  modify_executes : ...
  modify_input : ...
```

已证明的规范实现 `Harness.gateAlgebra`：

- 同步 `deny` 永不执行；
- `ask` 没有 broker 时 fail closed；
- broker `deny`/`escalate` 不执行；
- `modify` 用替换后的完整输入执行；
- 同步 `allow` 不经过 broker。

Codex 用 `Safety` 接入：`autoApprove → allow`、`askUser → ask`、`reject → deny`。
ZCode 用 `Check`/`BrokerDecision` 接入：`runTool` 直接满足契约。

### 2.7 PlanAlgebra：模式单调

```lean
structure PlanAlgebra (Mode Tool : Type) where
  allows : Mode → Tool → Bool
  plan : Mode
  plan_subset : ∀ m t, allows plan t = true → allows m t = true
```

ZCode 的 plan mode 接入这个契约：`modeAllows .plan t = true` 蕴含任何原模式都允许 `t`。
这保证「进入 plan 只收紧，不放松」。


### 2.8 PluginAlgebra：精确逆、补偿与不可逆残差

注册代数只覆盖 exact reversible effect。`Harness/Plugin.lean` 把插件 effect 分成四类：

| 模式 | 逆 | 卸载结果 |
|---|---|---|
| `pure` | 无 | `restored` |
| `exact` | 存在左逆 | `restored` |
| `compensating` | 只到 observational equivalence | `compensated` |
| `irreversible` | 不存在 | `irreversible` + residual |

核心结构：

```lean
structure Effect (S) where
  kind     : EffectKind
  forward  : S → S
  undo     : Option (S → S)
  residual : String
  owner    : Nat
```

- `Ledger.revert_exact`：全 exact 链精确回到起点；
- `irreversible_unload_never_restored`：不可逆 effect 不冒充精确逆；
- `Plugin.unload`：先检查不可逆，否则尝试 exact/compensating；
- `Engine.load_preserves_requires`：加载不破坏已有 `requires ⊆ provided`；
- `Engine.exact_unload_outcome`：精确插件的 engine 级卸载回到旧 state。

生命周期与事件面：

- `PluginStatus` / `PluginEvent` / `PluginRuntime.step`：非法生命周期转移返回 `none`；
- `disposed_cannot_activate`、`failed_cannot_activate`、`active_cannot_start`：
  终态/活跃态不能直接复活或重复启动；
- `HandlerOutcome` + `Handler.chain`：事件 handler 的 proceed/block/modify 语义；
- `chain_block_head`、`chain_modify_head`：block 短路，modify 传递新 payload；
- `LifecycleHooks`：start/stop/reload hook 各是一条 handler 链；
- `NestedPlugin.flatten` / `effects`：嵌套插件展平为有序 effect 链；
- `NestedPlugin.revert_exact`：全 exact 的嵌套树回到前态；
- `RuntimeTree.dispose_blocked_by_active_left/right`：子插件未 disposed 时父不能 dispose。

这把 DSH 的注册代数放进一个更宽、但更诚实的框架：**可逆注册仍精确，
不可逆副作用显式留下残差，空间依赖通过 `requires/provides` 表达。**
细节见 [plugin-framework.md](plugin-framework.md)。

---

## 3. 编排层：八个组件

执行框架描述「一个 agent 如何走完一步」；编排层描述「多个任务/agent 如何被调度、归属、取消」。
`Harness/Orchestration.lean` 把它拆成八个可组合组件：

| 组件 | 作用 | 关键定理 |
|---|---|---|
| `Task` | claim / complete / expire 生命周期 | `claim_requires_ready`、`complete_stale_epoch`、`complete_once`、`expire_poison` |
| `Dag` | 依赖就绪 | `ready_requires_dep_done`、`ready_task_member` |
| `Gate` | 决策门 | `gate_first_wins`、`gate_same_idempotent`、`gate_conflict_rejected` |
| `Queue` | ready / blocked / assigned 互斥 | `assigned_elsewhere_not_eligible`、`blocked_not_eligible` |
| `Grant` | 子权限 ≤ 父权限 | `grant_le_refl`、`grant_le_trans`、`child_permission_subset` |
| `Budget` | 预算准入 | `over_budget_not_admitted`、`under_budget_admitted` |
| `handoff` | 历史转移预算 | `handoff_history_le_cap`、`handoff_prompt_unchanged` |
| `Journal` | 先提交后生效 | `commit_acked`、`apply_effect_requires_commit`、`ack_implies_committed` |

核心机制：

- **开始不是无条件的**：`Task.canClaim` 同时要求 ready、依赖完成、gate 已开、预算允许、
  未被其他 assignee 占用；`Dag.ready` 还要求所有依赖已完成。
- **完成必须可归属**：`Task.complete` 要匹配 claim 时的 `epoch + token` 与 assignee；
  stale epoch/token 一律返回 `none`。
- **失败可回收**：`Task.expire` 递增 epoch；未到 `maxAttempts` 回到 ready，否则 blocked。
- **决策首个生效**：`Gate.resolve` 一旦有决议，重复同值成功，不同值拒绝。
- **权限单调**：`Grant.le` 是自反、传递的偏序；子 agent 的 read/write/exec 不得超出父。
- **预算硬约束**：`spent < limit` 才允许准入。
- **handoff 有界**：历史转移取 `min cap history`，新 prompt 不进入历史预算。
- **ack 不是完成**：`Journal.acked` 只表示 command 已提交；effect 必须发生在 commit 之后。

### 3.1 进展性、终止与公平性

`Harness/Unified.lean` 的 board 实例进一步证明调度层的活性性质：

- **单步进展性**：`b.noReady = false` 的 board 一定存在 ready 任务
  （`board_noReady_has_ready`）；若每个 ready 任务都有可 claim 的 agent，
  则存在可 claim 任务（`board_progress`）和一条 enabled 的 claim step
  （`board_progress_step`）。
- **顺序公平调度**：`Board.schedule` 按 `b.ids` 顺序完成每个任务；
  `Board.schedule_fair` 证明每个 id 最终 `completed`，`Board.schedule_all_completed`
  给出全完成，`board_terminates` 给出终止结果。
- **`System.run` 终止**：`fairSystem` 是带 `pending` 列表的 state-dependent 公平策略；
  `fair_run_schedule` 证明其 fuel 运行等于 `Board.schedule`，`fair_run_terminates`
  证明 `fairSystem.run b.ids.length (fairInit b)` 最终全 completed；它的 `commit` 恒等，
  事件追加仍由 `boardSystem` 的 `boardCommit` 负责。
- **前提**：`b.ids.Nodup`、初始每个任务可 claim、封闭 board（调度期间不新增任务）。
- **未证明**：任意 `System.policy` 都会终止；无界动态 `spawn` 下的终止；
  对抗性 scheduler 下的公平性；跨层递归 `run` 的终止。

### 3.2 扩展证明：ranking、公平、DAG、事件与并发

这些是 `Harness/Progress.lean`、`Harness/Dag.lean`、`Harness/Refinement.lean`、
`Harness/Concurrency.lean`、`Harness/Implementation.lean` 中新增的定理：

- **通用 ranking 终止**：`run_terminates_of_rank`。若每个未 halt 的 tick 都让
  `μ : S → Nat` 严格下降，则 `System.run k s` 在 `k ≤ μ s + 1` 内到达 halt 或 stuck。
- **公平性**：`fair_run_fair`。`fairSystem` 的 run 完成后，初始 `pending` 中每个 id
  都 `completed`，即顺序公平调度不饿死任务。
- **有限深度 spawn**：`spawnRun` 的深度是显式 fuel；`spawnRun_length_pos` 证明每个深度
  的结果非空，结构递归保证有限深度内终止。
- **良基 spawn**：`spawnRunWF` 用 `WellFounded.fix` 处理无界但良基的 spawn 关系；
  `spawnRunWF_unfold` 给出展开方程，`spawnRunWF_length_pos` 给出结果非空。
- **任意 policy 不总是终止**：`loopSystem` 永不 halt，`not_all_systems_halt` 证明
  「所有 `System` 都终止」这个无条件命题是假的；终止必须依赖 ranking/公平策略。
- **DAG 环检测与拓扑序存在性**：`Dag.ranked_acyclic`、`Dag.cycle_no_rank`；
  `Dag.topo_acyclic` 证明有拓扑序证书的 DAG 无环。`Dag.acyclic_has_topoRank`
  证明：若有限任务图在 `acyclicOn` 意义下无环，则存在拓扑 ranking `rank d`
  （前驱集合大小），因此拓扑序存在；`deps` 指向任务外节点不影响该 ranking。
- **事件级 finish**：`finishWithEvents_events` 证明 `finish` 追加
  `claimed` + `completed` 两条事件；`finishWithEvents_task` 证明任务投影不变。
- **fair → board 细化**：`fair_tick_refines_boardSteps` 把 fair tick 分解为 board 的
  claim + complete 两步；`board_claim_refines_task` 等把 board 操作投影到 Task。
- **取消/超时**：`cancelled_tick_none` 证明取消命令使 tick 停住；
  `old_worker_cannot_complete_after_expire` 证明超时后旧 worker 被 epoch 围栏拒绝；
  `concurrent_claim_exclusive` 证明并发 claim 互斥。
- **实现 refinement 接口**：`Refines` 的自反/传递，`machine_refines_system`
  把 `Machine.run` 接到 `machineToSystem.run`；不抽取 Rust/TS 代码。

统一视角（守卫式线性状态单子、分隔续延、workflow Petri net）见
[SYNTHESIS.md](../ThirdPartyAnalysis/Orchestration/SYNTHESIS.md)；
把单 agent 与编排统一成同一个递归 `System` 的视角见
[unified-view.md](unified-view.md)。


### 3.3 竞态资源

`Harness/Resource.lean` 用 `Lock` 建模独占端口/性能测试槽位：

- `exclusive_race_no_two_winners`：两个 agent 不可能同时拿到 grant；
- `release_requires_owner`：只有 owner 能 release；
- `release_transfers_to_head`：release 把锁转给 waiters 队首，并剔除释放者自身；
- `ordered_no_two_way_deadlock`：按资源顺序获取不会形成两方互相等待的环。

`Harness/ResourcePool.lean` 进一步把容量推广到 N：
`admit_wf`、`release_wf`、`grantHead_wf` 保持 `holders.length ≤ capacity`，
`grantHead_serves` 在队首未持有槽位时把 waiter 转成 holder；`grantHead_serves_of_wf`
从 `wf` 推出该前提，`capacity_one_no_two` 给出独占特例。

细节见 [resource-race.md](resource-race.md)。

### 3.4 任务/业务状态机

`Harness/Workflow.lean` 把镜头从框架转到业务任务：

- 单任务状态：`pending / ready / running / retrying / waiting / succeeded / failed / blocked / cancelled / rejected`；
- 并发组：`startAll` 要么全部启动，要么全不启动；
- 分叉/合并：`joinReady` 要求 DAG ready 且所有分支 succeeded；
- 失败/重试：失败进入 retrying 或 failed，retry 推进 epoch；
- 决策：调研 → 方案 → 裁决 → 接受/拒绝/撤销；
- 完备性：状态/动作枚举是完备的；`step` 的输出仍在枚举内（平凡），每个状态都有可达路径。

关键定理：`startAll_some_all_running`、`join_requires_all_branches`、
`failed_branch_blocks_join`、`retry_requires_retrying`、`retry_increments_epoch`、
`accept_requires_arbitrating`、`WorkStatus.mem_all`、`reachable_failed`、
`reachable_revoked`。细节见 [workflow.md](workflow.md)。

---

## 4. 统一 System：单 agent 与编排

`Harness/Calculus.lean` 补了 `System` 的语义层：`Trace`、`Refines`、`Bisim`、
`Invariant`、`Eventually`/`Always`/`LeadsTo`、`CapabilityOrder`。
`Bisim.trace_left` 证明 bisimulation 保持 trace，
`invariant_of_step_preserves` 把“单步保持 ⇒ 所有可达状态保持”变成通用定理。
`Harness/Composition.lean` 补 lockstep product，`Harness/Async.lean` 补异步交错、
非干扰、取消/超时和公平调度，`Harness/Persistence.lean` 补日志 replay、compact 和
`replay_snapshot`，`Harness/Plugin.lean` 补 reactive 激活与 start/stop 顺序，
`Harness/WaitGraph.lean` 补 wait-for graph 无环。
详见 [unified-theory.md](unified-theory.md)。

`Harness/Unified.lean` 把执行层与编排层收束成同一个守卫式、带线性凭证的状态机：

```lean
structure System (S C Cmd Cap : Type) where
  view    : S → C
  policy  : C → Cmd
  current : S → Option Cap
  guard   : S → Cap → Cmd → Prop
  step    : S → Cap → Cmd → Option (S × Cap)
  commit  : S → Cmd → S
  halt    : S → Cmd → Bool
  step_guard : ∀ s κ c s' κ', step s κ c = some (s', κ') → guard s κ c
```

一次转移是：

$$
\frac{\mathrm{guard}(s,\kappa,c)}{(s,\kappa) \xrightarrow{c} (s',\kappa')}
\qquad
\mathrm{step}(s,\kappa,c) = \mathrm{some}(s',\kappa')
$$

没有 `guard` 就返回 `none`。`current` 提供当前凭证：单 agent 是隐式 turn token，
编排是 dispatch / lease / parent-run。`commit` 把完成写成事件或视图。

回路：

```lean
def System.tick (m) (s) : Option (S × Cmd)
def System.run  (m) : Nat → S → S
```

已证明：

- `run_zero`、`run_stuck_no_cap`、`run_stuck_guard`；
- `run_halted`：一步 halt 后不再继续；
- `step_implies_guard`：`step` 成功蕴含 `guard`。

### 4.1 三个实例

| 实例 | `Cap` | `Cmd` | `commit` | 定理 |
|---|---|---|---|---|
| 单 agent `Machine` | `Unit`（隐式） | 工具调用 | 恒等/transcript | `machineToSystem`、`Machine.run_eq_system` |
| 单任务 `Task` | `Unit`（任务自身 epoch+token） | claim / complete / expire | 恒等 | `taskSystem`、`task_claim_step`、`task_stale_complete_none` |
| 多任务 `Board` | `Unit` | claim / complete / expire | 追加 `BoardEvent` | `boardSystem`、`board_claim_step`、`board_run_halted` |

- `Machine.run_eq_system`：单 agent 的 `Machine.run` 与 `System.run` 在相同 fuel 下完全一致。
- `boardSystem` 是多任务 board 级实例，`boardPolicy` 是 state-dependent 的
  claim/complete 调度器；`fairSystem` 进一步给出顺序公平策略
  与 `System.run` 终止（`fair_run_terminates`）。它们的进展性、顺序公平终止与公平性见
  [第 3.1 节](#31-进展性终止与公平性)。
- 单任务与多任务实例都用 `Task` 自身的 `epoch + token` 作为归属凭证；`Cap = Unit`
  只表示调度层不额外铸造凭证。
- `board_finish_eq_claim_complete` 证明 board 的 `finish` 不绕过 `Task.complete`；
  `Harness/Linear.lean` 的 `LinearCap` 把「不复制、不二次消费」形式化，
  `claim_blocks_other` 证明 claim 后其他 agent 不能再 claim。

### 4.2 Workflow-as-data 与外部恢复

`System` 假设转移关系固定、运行由 fuel 驱动。LoopForge 这类系统还需要：

- 运行状态携带一个冻结的 workflow 定义 `D`；
- human gate / 外部事件可以在 `waiting` 状态恢复运行；
- shared workspace、artifact、事件日志作为状态的一部分。

`Harness/WorkflowSystem.lean` 为此增加 `WorkflowSystem (D S C Cmd Cap)`：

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

`toSystem` 投影回统一 `System`（上下文为 `D × C`）；`runWith` 接受外部命令序列，
在 `waiting` 时走 `resume`，否则走显式 `step`/`commit`/`halt`。已证：

- `runWith_waiting_some` / `runWith_waiting_none` / `runWith_halt` / `runWith_stuck`；
- `resume_only_waiting`：外部恢复只在 `waiting` 时发生；
- `runWith_definition`：整条外部命令序列保持冻结的 workflow 定义。

LoopForge 的 run-level 实例在
`ThirdPartyAnalysis/Orchestration/LoopForgeSystem.lean`：`loopForgeSystem` 是
`System LoopRunState LoopRunState LoopRunCmd Unit`，`loopForgeWorkflowSystem` 再用
`WorkflowSystem` 接入 frozen workflow 与 human gate。`loopForge_runWith_definition`
把「重跑/打回不改变 workflow 快照」落成统一定理。

并行分支用 `Harness/Async.lean` 的 `SharedAsyncSystem`：共享全局状态 `G`，
每个组件有本地状态 `L`。`stepWith` 推进一个组件并写回 `G` 与该组件的本地状态；
`stepWith_local_other` / `runWith_local_untouched` 证明其他组件本地状态不变。
`ThirdPartyAnalysis/Orchestration/LoopForgeScheduler.lean` 把每个节点包成
`branchSystem n`，用 `runSchedule` 调度；`runSchedule_status_untouched` 证明没被
调度到的分支 status 不变，`runSchedule_wf` 保持 workflow 快照。

统一视角（守卫式线性状态单子、分隔续延、workflow Petri net）与边界见
[unified-view.md](unified-view.md)。

---

## 5. 设计空间：执行与编排

### 5.1 执行框架

把七个执行框架放在同一张表里：

| 轴 | FreeHand | Pi | DSH | Codex | ZCode | goose | Harness² |
|---|---|---|---|---|---|---|---|
| 事实来源 | 可变 transcript | append-only session tree | append-only event log | rollout + config | session + project rules | session + conversation | executable runs + harness tree |
| 模型可见上下文 | transcript 本身 | 活动分支投影 | 日志投影 | 请求装配 | 请求装配 | conversation 投影 | evidence tree + mission |
| 谁拥有 `put` | 模型（经文件） | harness | harness（只能经 event） | harness | harness | harness（effects） | proposer 编辑 c1..c8 |
| 动作空间 | 一个 bash | 工具注册表 | 工具/事件管线 | 命令/补丁 | 命令/补丁 | MCP tools | harness edits + probes |
| 执行门控 | 无 | 无/扩展 | 工具管线 | execpolicy + sandbox + approval | AST + per-invocation + broker | permission inspector + approval | proposal validation |
| 终止 | 无工具/预算 | 无工具/队列空 | 无欠账 | 请求完成 | 请求完成 | pass yield / 无 operation 适用 | k 轮 recursion 完成 |
| 框架接入 | Lens + Monotone | Lens | Log + Registry | Gate | Gate + Plan | Gate | Gate |

各框架的「上下文所有权」对照：

- **FreeHand**：`get ≈ id`，复杂度在 `adopt`（模型可改写状态）。
- **Pi**：`adopt = id`（历史不可变），复杂度在 `get`（树投影 + 压缩）。
- **DSH**：`adopt = id`，`get = derive log`，复杂度在 `δ`（可逆插件树）。
- **Harness²**：`adopt` 编辑 c1..c8 harness 与 experience library，`get` 是 evidence tree。

Codex、ZCode 与 goose 则把复杂度放在 `δ` 之前的 **guard**：

```
δ(s, a) = if guard(s, a) = allow then execute(s, a) else reject(s, a)
```

- Codex：`guard = execpolicy × sandbox × approval`，决策单位是整条命令，deny-wins。
- ZCode：`guard` 先按 AST 提取 required invocation，再 per-invocation 求值；
  `allow` 要求全部覆盖，`deny`/`ask` 任一命中；`ask` 进入 broker，可 `modify` 输入。
- goose：`guard` 先按 permission 模式查用户表（Never > Always > Ask），
  SmartApprove 再允许只读注解，扩展管理强制确认；确认前 approval operation yield。
- Harness²：`guard` 是 proposal validation；非法 proposal 重试一次后回退；
  selection 先提交 chosen run，judge 之后才读取它。

### 5.2 编排系统

| | Orca | Multica | Paperclip | T3 Code | DeerFlow | LoopForge |
|---|---|---|---|---|---|---|
| 工作单元 | Task + Dispatch | Issue | Issue / Task | Thread + Run | Coordinator Task / Worker Run | LOOP node / run |
| 路由 | coordinator / Run | assignee / squad leader | org chart + push/pull | parent thread / delegate | coordinator decision / worker assignment | conditional edge / default edge |
| 依赖 | Task DAG | `blocked_by` | blockers / `--needs` | delegation tree | `depends_on` / child task DAG | LOOP DAG |
| 并发/所有权 | dispatch | runtime + max concurrent tasks | fenced TTL lease + pool | thread/provider | capacity queue + execution epoch | parallel branches + runner lease |
| 完成权威 | active dispatch | assignee run | epoch + token | provider turn | all current-decision children succeed | generation + current attempt |
| 决策 | gate | autopilot admission | approval gate | permission mode | Coordinator 1–8 task plan | human gate / join rule |
| 取消 | dispatch / stop | run cancellation | pause holds | parent stop cascade | subtree fence + epoch advance | cancel branch + retry revive |
| 事件 | Run mailbox | execution log | issue events | event-sourced orchestrator | coordination task/execution ledger | run events / route.decided |

证明文件与关键定理：

- Orca：`ThirdPartyAnalysis/Orchestration/Orca.lean` —
  `worker_done_once`、`stale_dispatch_rejected`、`gate_first_resolution`、
  `peek_unchanged_after_check`、`stop_unknown_keeps_alive`。
- Multica：`ThirdPartyAnalysis/Orchestration/Multica.lean` —
  `unresolved_blocker_not_ready`、`all_blockers_resolved_ready`、
  `squad_routes_to_leader`、`skipped_no_dispatch`、`at_cap_no_dispatch`、
  `dispatch_routes_to_target`、`dispatch_targets_leader`。
- Paperclip：`ThirdPartyAnalysis/Orchestration/Paperclip.lean` —
  `assigned_not_pool_eligible`、`lease_held_not_eligible`、
  `stale_epoch_rejected`、`expire_requeues`、`expire_poison`、
  `single_assignee_after_claim`、`approve_fund_eligible`、`claim_expires_exactly`。
- T3 Code：`ThirdPartyAnalysis/Orchestration/T3Code.lean` —
  `delegated_permission_subset`、`stopSubtree`、`stop_parent_and_child`、
  `t3_ack_after_commit`、`t3_effect_requires_commit`、`t3_effect_after_commit`、
  `run_completed_checkpoint_pending`、`handoff_within_cap`。
- DeerFlow：`ThirdPartyAnalysis/Orchestration/DeerFlow.lean` —
  `Capacity.admit_wf`、`Capacity.release_fifo`、`total_cap_exhausted`、
  `same_call_different_dispatch_distinct`、`failed_dep_not_ready`、
  `decision_no_self_dependency`、`submit_rejects_invalid`、`submit_same_idempotent`、
  `rootOutcome_nil`、`root_success_requires_all`、`cancel_fences_old_epoch`。
- LoopForge：`ThirdPartyAnalysis/Orchestration/LoopForge.lean` —
  `acyclic_has_topoRank`、`selected_default_of_no_match`、`routing_never_dead_ends`、
  `classify_skip_of_allSuccess_skipped`、`classify_ready_has_selected`、
  `reset_preserves_strict_ancestor`、`spend_none_of_exhausted`、
  `stale_failure_rejected`、`retry_keeps_succeeded_sibling`、`retry_accepts_succeeded`、
  `stale_flag_stale`、`expire_fences_old_owner`；统一实例见 `LoopForgeSystem.lean` 的
  `loopForgeSystem`、`loopForgeWorkflowSystem`、`loopForge_runWith_definition`、
  `awaitGate_reaches_waiting`、`bumpGeneration_increases`、`loopForge_run_terminates_or_stuck`；
  并行调度见 `LoopForgeScheduler.lean` 的 `loopAsync`、`runStep_status_other`、
  `runSchedule_status_untouched`、`runSchedule_wf`、`runStep_start_ready`、
  `readiness_ready_has_selected`。

---

## 6. 组合起来的推论

把这些组件组合，可以得到几条跨系统的结论：

1. **终止是局部的**：只要单步 `halt` 为真，`run` 不再继续（`Machine.run_halted`）。
   它不依赖上下文/日志/门控的实现。
2. **fuel 上界只需要 `turn_le`**：无论每步做了什么，轮次不会超过 `turn s + n`
   （`MonotoneStep.run_turn_le`）。
3. **成本单调只需要 `cost_mono`**：取消、重试、压缩都不能让累计成本倒退
   （`MonotoneStep.run_cost_ge`）。
4. **日志投影是可组合的**：`derive` 对追加同态（`derive_append`），因此「先写日志再读」
   与「分两段读」一致；不可见事件可以任意插入（`derive_invisible`）。
5. **见证律排除隐藏改写**：如果一条消息出现在模型历史里，就一定有日志事件对应
   （`derive_witness`）；压缩只能插入一条被记录的摘要（`derive_projected`）。
6. **插件卸载是局部的**：LIFO 卸载只回收自己的注册（`RegistryAlgebra.lifo`）。
7. **门控失败关闭**：没有 broker 的 `ask` 不执行；同步 `deny` 不能被 broker 推翻
   （`GateAlgebra.ask_none_no_exec`、`deny_no_exec`）。
8. **plan 只收紧**：`PlanAlgebra.plan_subset`。

编排层再给出五条跨系统结论：

9. **开始受至少一层约束**：依赖、gate、预算、并发、租约不会同时失效。
10. **完成必须可归属**：dispatch、assignee+run、epoch+token、provider turn 至少一种凭据。
11. **取消/失败可回收**：requeue、poison-pill、blocker 解除、父停止级联。
12. **ack ≠ 完成**：ack 只表示 intent 已提交；effect 在 commit 后，provider turn 完成
    可以早于 checkpoint 提交。
13. **进展性不等于终止**：未 halt ⇒ 至少一条 claim step（`board_progress_step`）；
    在顺序公平调度 + 封闭 board + 初始可 claim 下，所有任务最终 completed
    （`board_terminates`）。任意 `System.policy` 的终止仍未证明。

---

## 7. 如何接入一个新系统

1. **定义状态/上下文/动作**，给出 `Machine`（或 `Lens` + `MonotoneStep`）。
2. **如果上下文是投影**，给出 `LogAlgebra`；证明 `derive` 的三条方程。
3. **如果注册可逆**，给出 `RegistryAlgebra`；证明 `mount/unmount/lifo`。
4. **如果有执行门控**，给出 `GateAlgebra`；证明 deny/ask/broker/modify 五条。
5. **如果有模式**，给出 `PlanAlgebra`；证明 `plan_subset`。
6. **领域定理**仍放在 `ThirdPartyAnalysis/`；适配层只做类型映射。

如果接入的是编排系统：

1. **定义工作单元**（Task/Issue/Thread），给出 `Task` 生命周期。
2. **给出依赖**（`Dag` 或 `blocked_by`），证明 ready 蕴含依赖完成。
3. **给出决策**（`Gate`），证明首个决议/冲突拒绝。
4. **给出并发/所有权**（`Queue` 或 lease），证明 assigned/blocked/epoch+token 互斥。
5. **给出权限/预算/handoff**（`Grant`、`Budget`、`handoff`）。
6. **给出事件顺序**（`Journal`），证明 ack 与 effect 都在 commit 之后。
7. **领域定理**放在 `ThirdPartyAnalysis/Orchestration/`，不要塞进通用层。

完成标准：`lake build` 通过，且新增证明不引入 `sorry`/`axiom`。

---

## 8. 证明边界

- **不形式化真实运行时**：Rust/TypeScript 调度、异步 fiber、syscall、网络、SQLite 持久化。
- **不形式化提示词文本**：prompt 内容属于配置/产品，不属于结构定律。
- **不形式化模型行为**：策略 `π` 是黑箱；我们只证明「给定策略，harness 的边界成立」。
- **不证明性能/基准结论**：Bitter Lesson、成本优势、分数领先都是经验结论。
- **抽象选择**：
  - FreeHand 的 token = 字符数替身；
  - Pi 的 `Step.toolBatch` 把工具调用/结果视为原子；
  - DSH 的 `Event`/`Msg` 是简化词汇；
  - Codex 的 sandbox 是路径/策略模型，不是 Seatbelt/bubblewrap；
  - ZCode 的 `Invocation` 是 token 列表，不是真实 `unbash` AST。
- **未覆盖**：并发竞态、取消时序、超时活性、真实权限规则表、Fig registry、TUI 协议、
  子 agent mailbox、动态 workflow。

编排层额外边界：

- **不实现具体环检测算法**：`Dag` 证明「ready 的依赖都已完成」；`Dag.acyclic_has_topoRank`
  证明有限无环图存在拓扑 ranking，但各系统的 `validateDAG` / Kahn 排序实现细节不在模型内。
- **不形式化真实事务/网络/时钟**：PostgreSQL `SKIP LOCKED`、HTTP 幂等键、cron 时区、
  远程 host、进程信号都只是模型外的实现。
- **不覆盖完整治理**：leader election、org chart 的传递闭包、三层预算结算、
  CAS label 冲突、plugin lifecycle 在编排层未接入（独立模型见 `Harness/Plugin.lean`）。
- **不覆盖 UI/CLI 协议**：六个系统的 Web/CLI 事件只保留编排决策所需的状态机。
- **进展性/终止有前提**：单步 deadlock freedom 是 `board_progress_step`；顺序公平终止
  需要 `Nodup`、初始任务可 claim、封闭 board。`fairSystem` 是显式 state-dependent
  公平策略，`fair_run_terminates` 只证这一个策略；任意 `System.policy`、无界动态 `spawn`、
  对抗性 scheduler 下的终止/公平性未证明。
- **DAG 拓扑序存在性已证**：`Dag.acyclic_has_topoRank` 在 `acyclicOn`（任务内无环）
  下给出拓扑 ranking，而不是排序后的显式 `order : List TaskId`；`deps` 指向任务外
  节点不影响 ranking，并给出按 ranking 排序的显式拓扑列表 `topoOrder`，`topo_topoOrder` 在依赖边闭合于任务集时证明它是拓扑序。
- **spawn 分两种**：`spawnRun` 是显式有限深度；`spawnRunWF` 需要 spawn 关系良基。
  无良基性的任意动态 spawn 可以发散（与 `loopSystem` 同理），不能无条件证明。
- **并发只覆盖所有权/取消/超时**：`concurrent_claim_exclusive` 是 claim 互斥；
  完整并发交错、取消时序、超时竞态与活性仍未建模。
- **线性凭证已建模但未强制**：`Harness/Linear.lean` 证明 `LinearCap` 不复制、不二次消费，
  并把 `Task` 的 `epoch + token` 接到凭证上；`System.Cap` 仍是任意类型，尚未要求所有
  `System` 实例必须使用 `LinearCap`。
- **Persistence 已接 trace**：`Trace.actionLog_eq` 证明 trace 的命令序列 replay 回最终状态；崩溃/网络/事务仍不在模型内。
- **实现 refinement 只到接口层**：`Refines`、`TraceRefines`、`ActionRefines`、`machine_refines_system` 是模型内关系；
  Rust/TS 实现到 Lean 的抽取/验证未做。

这些边界不影响结构定律，但意味着「证明通过」不等于「实现无漏洞」。实现正确性仍需要
测试、审计和运行时验证。

---

## 9. 定理索引

| 主题 | Lean 定理 |
|---|---|
| lens 读回 | `Harness.Lens.get_put'` |
| lens 原样写回 | `Harness.Lens.put_get'` |
| 回路零步 | `Harness.Machine.run_zero` |
| 回路一步 | `Harness.Machine.run_succ` |
| halt 吸收 | `Harness.Machine.run_halted` |
| fuel 轮次上界 | `Harness.MonotoneStep.run_turn_le` |
| 成本单调 | `Harness.MonotoneStep.run_cost_ge` |
| 投影同态 | `Harness.LogAlgebra.derive_append` |
| 不可见事件 | `Harness.LogAlgebra.derive_invisible` |
| 可见事件追加 | `Harness.LogAlgebra.derive_visible` |
| 见证律 | `Harness.LogAlgebra.derive_witness` |
| 压缩投影 | `Harness.LogAlgebra.derive_projected` |
| 注册 LIFO | `Harness.RegistryAlgebra.lifo` |
| gate deny | `Harness.gateRun_deny_no_exec` |
| gate ask fail closed | `Harness.gateRun_ask_none_no_exec` |
| gate modify | `Harness.gateRun_modify_input` |
| plan 子集 | `Harness.PlanAlgebra.plan_subset` |

统一 System：

| 主题 | Lean 定理 |
|---|---|
| tick | `Harness.Unified.System.tick` |
| run | `Harness.Unified.System.run` |
| 无凭证停住 | `Harness.Unified.run_stuck_no_cap` |
| guard 失败停住 | `Harness.Unified.run_stuck_guard` |
| halt 吸收 | `Harness.Unified.run_halted` |
| step 蕴含 guard | `Harness.Unified.step_implies_guard` |
| Machine 嵌入 | `Harness.Unified.machineToSystem` |
| Machine 等价 | `Harness.Unified.Machine.run_eq_system` |
| 单任务 System | `Harness.Unified.taskSystem` |
| 多任务 Board System | `Harness.Unified.boardSystem` |
| 公平调度 System | `Harness.Unified.fairSystem` |
| 公平 run = schedule | `Harness.Unified.fair_run_schedule` |
| 公平 run 终止 | `Harness.Unified.fair_run_terminates` |
| goose session System | `Harness.Adapters.Goose.gooseSystem` |
| goose WorkflowSystem | `Harness.Adapters.Goose.gooseWorkflowSystem` |
| Harness² recursion System | `Harness.Adapters.Harness2.harness2System` |
| Harness² WorkflowSystem | `Harness.Adapters.Harness2.harness2WorkflowSystem` |
| finish = claim+complete | `Harness.Unified.board_finish_eq_claim_complete` |
| claim 后 complete | `Harness.Unified.claim_then_complete` |
| 线性凭证 issue | `Harness.Linear.issue_twice_none` |
| 线性凭证 consume | `Harness.Linear.consume_twice_none` |
| claim 阻塞他人 | `Harness.Linear.claim_blocks_other` |
| ranking 终止 | `Harness.Progress.run_terminates_of_rank` |
| 公平 run | `Harness.Progress.fair_run_fair` |
| 有限深度 spawn | `Harness.Progress.spawnRun_length_pos` |
| 良基 spawn | `Harness.Progress.spawnRunWF_unfold` |
| 任意 policy 不总终止 | `Harness.Progress.not_all_systems_halt` |
| DAG 拓扑序 ⇒ 无环 | `Harness.Dag.topo_acyclic` |
| DAG 环 ⇒ 无 ranking | `Harness.Dag.cycle_no_rank` |
| 无环 DAG 有拓扑 ranking | `Harness.Dag.acyclic_has_topoRank` |
| finish 事件级 | `Harness.Refinement.finishWithEvents_events` |
| fair → board 细化 | `Harness.Refinement.fair_tick_refines_boardSteps` |
| board → Task 细化 | `Harness.Refinement.board_claim_refines_task` |
| 取消后停住 | `Harness.Concurrency.cancelled_tick_none` |
| 超时 epoch 围栏 | `Harness.Concurrency.old_worker_cannot_complete_after_expire` |
| 实现 refinement | `Harness.Implementation.machine_refines_system` |

编排层：

| 主题 | Lean 定理 |
|---|---|
| claim 前置 | `Harness.Orchestration.claim_requires_ready` |
| 依赖就绪 | `Harness.Orchestration.ready_requires_dep_done` |
| stale epoch | `Harness.Orchestration.complete_stale_epoch` |
| stale token | `Harness.Orchestration.complete_stale_token` |
| 只完成一次 | `Harness.Orchestration.complete_once` |
| 租约回收 | `Harness.Orchestration.expire_requeue` |
| poison pill | `Harness.Orchestration.expire_poison` |
| gate 首决议 | `Harness.Orchestration.gate_first_wins` |
| gate 冲突 | `Harness.Orchestration.gate_conflict_rejected` |
| 队列互斥 | `Harness.Orchestration.assigned_elsewhere_not_eligible` |
| 权限子集 | `Harness.Orchestration.child_permission_subset` |
| 预算拒绝 | `Harness.Orchestration.over_budget_not_admitted` |
| handoff 上界 | `Harness.Orchestration.handoff_history_le_cap` |
| ack 已提交 | `Harness.Orchestration.commit_acked` |
| effect 需提交 | `Harness.Orchestration.apply_effect_requires_commit` |
| `noReady = false` ⇒ ready | `Harness.Unified.board_noReady_has_ready` |
| 可 claim 任务 | `Harness.Unified.board_progress` |
| 单步 claim 进展 | `Harness.Unified.board_progress_step` |
| 顺序调度完成 | `Harness.Unified.Board.schedule_completes` |
| 公平性 | `Harness.Unified.Board.schedule_fair` |
| 全完成 | `Harness.Unified.Board.schedule_all_completed` |
| 终止结果 | `Harness.Unified.board_terminates` |
EOF