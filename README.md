# Harness Formal

七种 coding-agent harness 与六个编排系统的共同框架，以及它们在 Lean 4 中的实例证明。

调研对象：

- [microsoft/FreeHand](https://github.com/microsoft/FreeHand)
- [earendil-works/pi](https://github.com/earendil-works/pi)
- [deepseek-ai/deepseek-harness](https://github.com/deepseek-ai/deepseek-harness)
- [openai/codex](https://github.com/openai/codex)
- [zai-org/ZCode](https://github.com/zai-org/ZCode)
- [aaif-goose/goose](https://github.com/aaif-goose/goose)
- [google-research/harness2](https://github.com/google-research/harness2)
- 编排：[Orca](ThirdPartyAnalysis/Orchestration/Orca.lean)、
  [Multica](ThirdPartyAnalysis/Orchestration/Multica.lean)、
  [Paperclip](ThirdPartyAnalysis/Orchestration/Paperclip.lean)、
  [T3 Code](ThirdPartyAnalysis/Orchestration/T3Code.lean)、
  [DeerFlow](ThirdPartyAnalysis/Orchestration/DeerFlow.lean)、
  [LoopForge](ThirdPartyAnalysis/Orchestration/LoopForge.lean)

本仓库做四件事：

1. 把七份独立的 Lean 证明迁移到统一工程。
2. 在 `Harness/Framework.lean` 中证明共同框架的定律；每个 harness 通过 `Harness/Adapters/` 接入框架。
3. 在 `Harness/Orchestration.lean` 中证明通用编排组件，并在
   `ThirdPartyAnalysis/Orchestration/` 给出六个编排系统的独立领域证明。
4. 用 `docs/framework.md` 给出框架总纲，用
   `ThirdPartyAnalysis/Orchestration/OVERVIEW.md` 给出编排系统总览。

## 构建

需要 Lean 4.36.0（`lean-toolchain` 已固定）。

```bash
lake build
```

无 Mathlib 依赖。定理使用 Lean 标准公理：`propext`、部分 `Quot.sound`，以及
`Classical.choice`（来自 `open Classical` 与 `noncomputable` 定义）。

## 仓库结构

```text
Harness/
  Framework.lean          # 通用框架与定理
  Orchestration.lean      # 通用编排理论
  Unified.lean            # 统一 System 与 Machine/Task/Board/Fair 实例
  Linear.lean             # 线性凭证与 Task 的 epoch+token 凭证
  Progress.lean           # ranking 终止、公平性、有限深度 spawn
  Dag.lean                # DAG 环检测与拓扑序存在性
  Refinement.lean         # 事件级 finish、board→Task、fair→board 细化
  Concurrency.lean        # 取消、超时 fencing、并发 claim 互斥
  Implementation.lean     # 实现→抽象 refinement 接口
  Plugin.lean             # 统一插件：精确逆、补偿、不可逆残差
  Workflow.lean           # 任务/业务状态机：分叉合并、并发组、重试、裁决
  WorkflowSystem.lean     # 统一扩展：workflow-as-data + 外部恢复
  Calculus.lean           # trace/refinement/invariant/liveness 语义
  Composition.lean        # lockstep product 组合
  Async.lean              # 异步交错、非干扰、公平调度
  Resource.lean           # 竞态资源：独占锁、等待队列、有序获取
  ResourcePool.lean       # N-slot 资源池与容量不变量
  WaitGraph.lean          # wait-for graph 无环
  Persistence.lean        # 事件日志与 replay
  Scheduler.lean          # 调度器/交错 API
  Security.lean           # 标签非干扰：静态 scope + 动态标签
  Boundary.lean           # 信任与执行边界
  Cancel.lean             # 取消/错误状态机
  Transaction.lean        # 日志幂等、隔离与恢复
  Linearizability.lean    # 顺序链与线性化
  Adapters/               # 每个 harness 接入框架的桥
    FreeHand.lean
    Pi.lean
    Dsh.lean
    Codex.lean
    ZCode.lean
    Goose.lean
    Harness2.lean
ThirdPartyAnalysis/       # 第三方分析：独立领域证明
  FreeHand.lean
  Pi.lean
  Dsh.lean
  Codex.lean
  ZCode.lean
  Goose.lean
  Harness2.lean
  Orchestration/          # 六个编排系统的证明
    Orca.lean
    Multica.lean
    Paperclip.lean
    T3Code.lean
    DeerFlow.lean
    LoopForge.lean
    LoopForgeSystem.lean
    LoopForgeScheduler.lean
    OVERVIEW.md
    SYNTHESIS.md
    README.md
  README.md
ThirdPartyAnalysis.lean   # 第三方分析库入口
Harness.lean              # 汇总入口
docs/
  framework.md            # 框架总纲
  instances.md            # 实例映射与定理索引
  unified-evaluation.md   # 统一视角下的评价
  plugin-framework.md     # 统一插件框架：可逆/补偿/不可逆
  workflow.md             # 任务/业务状态机与完备性
  unified-theory.md       # 统一理论的语义/组合/持久化层
  unified-view.md         # Agent 与编排的统一视角
  resource-race.md        # 竞态资源与死锁顺序
  completion.md           # 整体证明清单与边界
```

## 框架一页

一个 harness 是一个带 adopt 的反馈回路：

```mermaid
flowchart LR
  S((状态 S)) -- adopt --> S
  S -- get --> C((模型可见上下文 C))
  C -- policy π --> A((动作 A))
  A -- step δ --> S
  A -- halt --> E[结束]
```

$$
s_{n+1} = \delta\bigl(s_n,\ \pi(\mathrm{get}(\mathrm{adopt}(s_n)))\bigr)
$$

七个执行组件 + 一个插件生命周期框架：

| 组件 | 作用 | 关键定律 |
|---|---|---|
| `Lens` | `get`/`put` 上下文 | `get (put s c) = c`、`put s (get s) = s` |
| `Machine` | 回路与终止 | `run_halted`：halt 后不再继续 |
| `MonotoneStep` | 轮次/成本 | fuel 轮次上界、成本单调 |
| `LogAlgebra` | 事件日志投影 | 追加同态、不可见事件、见证律、压缩投影 |
| `RegistryAlgebra` | 可逆插件 | 挂载/卸载、clean、LIFO 还原 |
| `GateAlgebra` | 执行门控 | deny 不执行、无 broker fail closed、modify 替换输入 |
| `PlanAlgebra` | 模式单调 | plan 允许集合 ⊆ 原模式允许集合 |
| `PluginAlgebra` | 精确逆 / 补偿 / 不可逆 | exact 回到前态、不可逆只留残差 |

编排层另有八个组件：`Task`、`Dag`、`Gate`、`Queue`、`Grant`、`Budget`、`handoff`、
`Journal`，见 [框架总纲 §3](docs/framework.md)；六个编排系统的证明见
[Agent 编排](ThirdPartyAnalysis/Orchestration/OVERVIEW.md)。

## 编排一页

编排层把一次交付拆成四个可组合判定：

```text
Orchestrator = schedule ∘ admit ∘ own ∘ commit
```

- `admit`：依赖、gate、预算、并发、租约是否允许开始；
- `own`：dispatch / lease / epoch / token 谁拥有这次执行；
- `schedule`：ready 集合、条件路由、汇合规则；
- `commit`：事件先提交，effect 后生效。

通用编排组件在 `Harness/Orchestration.lean`：`Task`、`Dag`、`Gate`、`Queue`、
`Grant`、`Budget`、`handoff`、`Journal`。多任务执行实例在 `Harness/Unified.lean`
（`taskSystem`、`boardSystem`、`fairSystem`）；`Harness/WorkflowSystem.lean`
补上 workflow-as-data 与 human-gate 外部恢复；`Harness/Async.lean` 的
`SharedAsyncSystem` 处理共享状态下的并行分支。

| 系统 | 工作单元 | 准入 / 路由 | 完成权威 | 关键定理 |
|---|---|---|---|---|
| Orca | Task + Dispatch | Task DAG、dispatch gate | active dispatch | `dispatch_identifies_task`、`worker_done_once`、`fenced_worker_cannot_complete` |
| Multica | Issue | `blocked_by`、并发上限、squad 路由 | assignee + run | `unresolved_blocker_not_ready`、`at_cap_no_dispatch`、`dispatch_routes_to_target` |
| Paperclip | Issue / Task | 预算、审批、org chart、TTL lease | `claimEpoch + claimToken` | `approve_fund_eligible`、`claim_expires_exactly`、`expire_poison` |
| T3 Code | Thread + Run | delegation tree、permission | parent thread / run | `stopSubtree`、`stop_parent_and_child`、`t3_effect_after_commit` |
| DeerFlow | Coordinator Task / Worker Run | capacity / quota / `depends_on` | execution epoch + decision | `submit_rejects_invalid`、`rootOutcome_nil`、`cancel_fences_old_epoch` |
| LoopForge | LOOP node / run | join rule、human gate、runner lease | generation + attempt | `awaitGate_reaches_waiting`、`bumpGeneration_increases`、`loopForge_run_terminates_or_stuck` |

六个系统共享同一套「状态 + 守卫 + 凭证 + 提交」视角，但代码形态不同：

- `ThirdPartyAnalysis/Orchestration/` 下是各自的独立领域模型；
- `LoopForgeSystem.lean` 把 LoopForge 进一步装配成 `loopForgeSystem`
  （`System LoopRunState LoopRunState LoopRunCmd Unit`），并用 `loopForgeWorkflowSystem`
  接入 frozen workflow 与 human gate；
- `LoopForgeScheduler.lean` 用 `SharedAsyncSystem` 装配并行分支调度；
- 其余五个系统的统一化比较见
  [SYNTHESIS.md](ThirdPartyAnalysis/Orchestration/SYNTHESIS.md)。

细节与边界见
[编排系统总览](ThirdPartyAnalysis/Orchestration/OVERVIEW.md)。

## 实例接线

| Harness | 接入的组件 | 入口定理 |
|---|---|---|
| FreeHand | `Lens`、`MonotoneStep` | `FreeHandFramework.lens_get_put`、`fuel_turn_bound` |
| Pi | `Lens` | `PiFramework.branch_get_put`、`switch_preserves_store` |
| DSH | `LogAlgebra`、`RegistryAlgebra` | `DshFramework.witness_via_framework`、`lifo_via_framework` |
| Codex | `GateAlgebra` | `CodexFramework.gateAlgebra`、`deny_wins_maps` |
| ZCode | `GateAlgebra`、`PlanAlgebra` | `ZCodeFramework.gateAlgebra`、`plan_subset_instance` |
| goose | `GateAlgebra`、`System`、`WorkflowSystem` | `GooseFramework.gateAlgebra`、`goose_runWith_definition` |
| Harness² | `GateAlgebra`、`System`、`WorkflowSystem` | `Harness2Framework.gateAlgebra`、`harness2_runWith_plan` |

每个 harness 的领域定律仍保留在 `ThirdPartyAnalysis/`；`Adapters` 只做类型映射和契约实例化，不重写领域证明。

## 文档

- [框架总纲](docs/framework.md)
- [实例映射与定理索引](docs/instances.md)
- [Agent 编排：六个系统的形式化](ThirdPartyAnalysis/Orchestration/OVERVIEW.md)
- [Agent 编排的统一视角](ThirdPartyAnalysis/Orchestration/SYNTHESIS.md)
- [Agent 与编排的统一视角](docs/unified-view.md)
