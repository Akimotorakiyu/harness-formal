# Agent 与编排的统一视角

## 0. 一句话

单 agent 与编排不是两层不同的东西，而是**同一个递归状态机的两种粒度**：

> 把 `spawn` 当成工具调用，编排就是单 agent；  
> 把 `step` 当成工作项，单 agent 就是编排的一个叶子。

---

## 1. 统一机器

把单 agent 的 `(S, C, A, get, adopt, π, δ, halt)` 扩展一个**线性凭证** `K`：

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

没有 `guard`，就返回 `none`。这和编排里的 `Task.canClaim` / `Task.complete`、
单 agent 里的 approval / sandbox 是同一个形状。

---

## 2. 两个实例

| | 单 agent | 编排 |
|---|---|---|
| `S` | transcript + meta | board / tree / event log |
| `Cmd` | `tool_call`、`stop` | `spawn`、`claim`、`complete`、`cancel`、`resolve_gate` |
| `Cap` | **隐式 run token**（当前 turn 的持有权） | **显式凭证**：dispatch / assignee+run / epoch+token / parent-run |
| `view` | transcript / branch / log | ready set / queue / org chart |
| `policy` | 模型 | scheduler / coordinator / squad leader |
| `guard` | approval、sandbox、budget | deps、gate、budget、concurrency、permission |
| `step` | 执行工具 | 派遣、认领、完成、取消、委派 |
| `commit` | append transcript / log | append event / mailbox / issue event |
| `halt` | 无工具调用 | 无欠账 / 无 ready / 队列空 |

关键差别只有一个：

- 单 agent 的 `Cap` 是**循环隐含持有**的——当前 turn 就是凭证。
- 编排的 `Cap` 被**显式铸造、传递、过期、校验**——dispatch、lease、parent run。

所以编排不是「另一个东西」，而是把单 agent 的隐式 run token 显式化，
并把 `Cmd` 从工具调用扩展到控制命令。

---

## 3. 递归视角

定义一个统一的 `run`：

```text
run(item, S) =
  if halt(item, S) then S
  else
    c = policy(view(item, S))
    match step(item, S, c) with
    | none       => S                 -- guard 失败
    | some(S',κ) => run(item, commit(S', c))
```

- **单 agent**：`run` 只跑一个 item，`step` 是工具执行。
- **编排**：`run` 跑一棵 item 树 / DAG；`spawn(child)` 在 `step` 里递归调用
  `run(child)`，`complete` 把结果 fold 回父 item。

读成 recursion scheme：

- 单 agent = 一层的 **unfold**（不断产生 action）。
- 编排 = 对子结果的 **fold**（catamorphism）。
- 合起来 = 每个节点上的 **hylomorphism**：`run` 在父节点 unfold 控制命令，
  在子节点 fold 完成结果。

这也解释了为什么同一个系统可以「既是 agent 又是 orchestrator」：

- T3 的 parent thread 是 agent，`delegate_task` 是它的工具。
- Orca 的 coordinator 是 agent，`worker-start` 是它的工具。
- Multica 的 squad leader、Paperclip 的 CEO 也一样。
- 反过来，任何 agent 都可以被编排成一个 item。

---

## 4. 十三个系统的 `Cap` 统一表

| 系统 | 单/编排 | `Cap` 形态 | `commit` |
|---|---|---|---|
| FreeHand | 单 | 隐式 turn token | transcript 写回 |
| Pi | 单 | 隐式 run token | session tree entry |
| DSH | 单 | 隐式 run token | event log |
| Codex | 单 | approval ticket / sandbox policy | rollout |
| ZCode | 单 | permission broker ticket | session event |
| goose | 单 | 隐式 run token / approval ticket | session + conversation |
| Harness² | meta | 隐式 run token / recursion budget | executable runs + harness tree |
| Orca | 编排 | `dispatchId` | Run mailbox |
| Multica | 编排 | `assignee + runId` | execution log |
| Paperclip | 编排 | `claimEpoch + claimToken` | issue events |
| T3 Code | 编排 | `parent thread + run` | event-sourced journal |
| DeerFlow | 编排 | `execution epoch + current decision` | coordination task/execution ledger |
| LoopForge | 编排 | `run generation + attempt` | run events / node artifacts |

统一之后，「完成必须可归属」对十三个系统是同一句话：

> **没有当前 `Cap`，`complete` 返回 `none`。**

单 agent 里这表现为「只有当前 turn 能写 transcript」；编排里表现为 stale epoch/token、
错误 dispatch、错误 assignee 一律拒绝。

---

## 5. 统一后的定理形状

只要 `System` 满足：

1. `guard` 失败时 `step` 返回 `none`；
2. `Cap` 不被复制，`claim` 产生、`complete/expire` 消费；
3. `commit` 只追加事件/视图，不隐藏改写；
4. `halt` 是吸收态；

那么同一组定理对两层都成立：

- **终止**：`halt` 之后 `run` 不再前进。
- **线性**：没有当前 `Cap` 不能完成。
- **可归属**：每次完成都对应一个尚未过期的凭证。
- **可回收**：凭证过期后回到 ready 或 blocked。
- **可审计**：完成对应 `commit` 里的一条事件。

这些性质已经收束到 `Harness/Unified.lean`：

- 统一回路：`System.run_zero`、`run_stuck_no_cap`、`run_stuck_guard`、`run_halted`、
  `step_implies_guard`。
- 单 agent 实例：`machineToSystem`、`Machine.run_eq_system`（`Machine.run` 与
  `System.run` 在相同 fuel 下完全一致）。
- 编排单元实例：`taskSystem`、`task_claim_step`、`task_stale_complete_none`、
  `task_expire_step`。
- 多任务 board 实例：`boardSystem`、`board_claim_step`、`board_claim_guard_rejected`、
  `board_complete_stale`、`board_expire_step`、`board_claim_preserves_other`、
  `board_commit_appends`、`board_run_halted`。
- workflow-as-data + 外部恢复：`Harness/WorkflowSystem.lean` 的 `WorkflowSystem`、
  `toSystem`、`runWith`、`runWith_waiting_some/none`、`runWith_halt`、
  `runWith_definition`、`resume_only_waiting`；它把冻结的 workflow 定义与 human gate
  的 `resume` 接入统一 `System`，同时保持 `runWith` 不改变定义。
- LoopForge 实例：`ThirdPartyAnalysis/Orchestration/LoopForgeSystem.lean` 的
  `LoopRunState`、`loopForgeSystem`、`loopForgeWorkflowSystem`、
  `loopForge_step_implies_guard`、`complete_stale_generation_rejected`、
  `complete_stale_failure_rejected`、`complete_late_success_accepted`、
  `awaitGate_reaches_waiting`、`bumpGeneration_increases`、
  `reject_preserves_workspace`、`loopForge_runWith_definition`、
  `loopForge_run_terminates_or_stuck`。
- goose 实例：`Harness/Adapters/Goose.lean` 的 `GooseRunState`、`gooseSystem`、
  `gooseWorkflowSystem`、`step_guard`、`step_mode`、`resume_waiting`、
  `goose_runWith_definition`；approval 是外部 `resume`。
- Harness² 实例：`Harness/Adapters/Harness2.lean` 的 `Harness2RunState`、
  `harness2System`、`harness2WorkflowSystem`、`step_guard`、`step_plan`、
  `resume_waiting`、`harness2_runWith_plan`；judge 是外部 `resume`。
- 共享状态异步调度：`Harness/Async.lean` 的 `SharedAsyncSystem`、`SharedState`、
  `stepWith_local_other`、`runWith_local_untouched`、`stepWith_guard`；
  `ThirdPartyAnalysis/Orchestration/LoopForgeScheduler.lean` 的 `loopAsync`、
  `runStep_eq_stepWith`、`runStep_status_other`、`runSchedule_status_untouched`、
  `runSchedule_wf`、`runStep_start_ready`、`readiness_ready_has_selected`。
- board 进展性：`board_noReady_has_ready`（`noReady = false` ⇒ 存在 ready 任务）、
  `board_progress`（`noReady = false` + ready 任务可 claim ⇒ 存在可 claim 任务）、
  `board_progress_step`（存在一条 enabled 的 claim step）、
  `board_claimable_step`（可 claim ⇒ step 成功）。
- board 终止与公平性：`Board.schedule` 按 `b.ids` 顺序执行
  `finish`（claim + completed）；`Board.schedule_completes` / `Board.schedule_fair`
  证明每个 id 最终 completed，`Board.schedule_all_completed` 给出全完成，
  `board_terminates` 给出终止结果。
- **`System.run` 终止**：`fairSystem` 是带 `pending` 列表的 state-dependent 公平策略；
  `fair_run_schedule` 证明它的 fuel 运行等于 `Board.schedule`，
  `fair_run_terminates` 证明 `fairSystem.run b.ids.length (fairInit b)` 最终全 completed。
  `fairSystem` 只建模调度层，`commit` 恒等；事件追加仍由 `boardSystem` 的
  `boardCommit` 负责。
- **`finish` 合法性**：`claim_then_complete` 证明 claim 后 complete 成功；
  `board_finish_eq_claim_complete` 证明 `finish` 等价于合法的 claim + complete 两步，
  不再绕过 `Task.complete` 的 epoch/token 校验。
- **线性凭证**：`Harness/Linear.lean` 的 `LinearCap` 证明
  `issue_twice_none`、`consume_twice_none`、`issue_consume_roundtrip`；
  `taskCap_claim` / `taskCap_complete_none` 把 `Task` 的 `epoch + token` 接成凭证，
  `claim_blocks_other` 证明 claim 后另一个 agent 不能再 claim。
- **扩展证明**：`Harness/Progress.lean` 的 `run_terminates_of_rank`（ranking 终止）、
  `fair_run_fair`（顺序公平）、`spawnRun`（有限深度递归）、`spawnRunWF`
  （良基无界 spawn）、`not_all_systems_halt`（任意 policy 终止是假命题）；`Harness/Dag.lean` 的
  `topo_acyclic` / `cycle_no_rank` / `acyclic_has_topoRank`；`Harness/Refinement.lean` 的
  `finishWithEvents_events`、`fair_tick_refines_boardSteps`、`board_claim_refines_task`；
  `Harness/Concurrency.lean` 的取消/超时围栏；`Harness/Implementation.lean` 的
  `machine_refines_system`。
- 底层领域证明仍在 `Harness/Framework.lean` 与 `Harness/Orchestration.lean`；
  具体系统仍在 `ThirdPartyAnalysis/` 与 `ThirdPartyAnalysis/Orchestration/`。

---

## 6. 一句话总结

> **单 agent 是 `Cap` 隐式、`Cmd` 为工具调用的 `System`；  
> 编排是 `Cap` 显式、`Cmd` 为控制命令的 `System`。  
> 两者是同一个递归守卫状态机在不同粒度上的实例。**

性能、基准、产品形态仍然各说各好；但机制上，它们不是两套东西。
横向比较见 [unified-evaluation.md](unified-evaluation.md)；
插件 effect 的精确逆/补偿/不可逆框架见 [plugin-framework.md](plugin-framework.md)。

---

## 7. 边界

- 这是**结构统一**，不是行为等价：单 agent 的内部策略与编排的调度策略仍是各自实现。
- `System` 已在 `Harness/Unified.lean` 中形式化，并接入 `Machine`、单个 `Task`、
  多任务 `Board` 与 LoopForge run-level 实例；`Harness/WorkflowSystem.lean` 进一步补上
  workflow-as-data 与外部恢复。
- `boardSystem` 的 DAG/queue/gate/budget 仍由 `Task` 字段与
  `Harness/Orchestration.lean` 的组件表达。
- 已证明**单步进展性 / deadlock freedom**：`noReady = false` 且 ready 任务可 claim 时，
  存在 enabled claim step；真正的 halt 条件是 `Board.allTerminal`。
- 已证明**顺序公平调度的终止与公平性**：`Board.schedule` 按 `b.ids` 顺序完成每个任务；
  前提是 `b.ids.Nodup`、初始任务都可 claim、board 在调度期间不新增任务。
- 已证明 **`fairSystem` 的 `System.run` 终止**：显式 pending 列表 + 顺序公平策略下，
  `fair_run_terminates` 给出全完成。
- 尚未证明：任意 `System.policy`（包括 `boardSystem.policy`）都会终止；无界动态 `spawn`
  下的终止；对抗性 scheduler 下的公平性；跨层递归 `run` 的终止；完整并发交错与
  取消/超时竞态。有限任务图无环时，拓扑 ranking 已由 `acyclic_has_topoRank` 给出；
  给出的是 ranking 而非显式排序列表。
- 线性凭证已建模在 `Harness/Linear.lean`，但 `System.Cap` 仍是任意类型；
  尚未强制所有 `System` 实例必须使用 `LinearCap`。
- `System.run` 有 fuel 上界，但没有证明递归 `spawn` 的跨层终止性；递归深度与栈安全
  仍是运行时问题。
- 十三个系统的产品形态、UI、持久化后端、网络协议不在此视角内。
