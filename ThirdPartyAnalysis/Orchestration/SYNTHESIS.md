# Agent 编排的统一视角

## 0. 一句话

编排不是「怎么让 agent 更聪明」，而是：

> **在一个偏序工作集上，带线性凭证与事件提交的守卫式状态转移。**

六个系统（Orca / Multica / Paperclip / T3 Code / DeerFlow / LoopForge）不是六个竞争答案，
而是同一个转移函数在不同位置放置守卫、凭证与提交语义的特殊解。

---

## 1. 一个式子

把一次编排动作写成：

$$
\delta : S \times K \to C \rightharpoonup S \times K
$$

- `S`：全局状态（任务、租约、队列、事件）。
- `C`：命令（create / claim / complete / fail / cancel / delegate / resolve）。
- `K`：**线性凭证**（linear capability）——同一时刻只能有一个持有者。
- `⇀`：守卫失败返回 `none`，不是抛异常。

具体到任务：

$$
\text{claim}(w,a,S) =
\begin{cases}
S[w \mapsto \text{running}(a,\ \text{epoch}+1)] \otimes \text{lease}(a,\text{epoch}+1)
  & \text{if } \mathrm{ready}(w,S)\\
\text{none} & \text{otherwise}
\end{cases}
$$

$$
\mathrm{ready}(w,S) =
\mathrm{depsDone} \wedge \mathrm{gateOpen} \wedge \mathrm{budgetOk}
\wedge \mathrm{slotFree} \wedge \mathrm{permOk}
$$

$$
\text{complete}(w,\kappa,o,S) =
\begin{cases}
S[w \mapsto o] \otimes \text{event}(\text{commit})
  & \text{if } \kappa = \text{current lease}\\
\text{none} & \text{otherwise}
\end{cases}
$$

这对应 `Harness/Orchestration.lean` 中的 `Task.canClaim`、`Task.complete`、`Gate`、
`Grant`、`Budget`、`Journal`。

---

## 2. 六个系统 = 五元组的不同取值

把编排写成：

$$
\mathcal{O} = (W,\ \le,\ G,\ \kappa,\ E)
$$

- `W`：工作单元集合。
- `≤`：依赖 / 委派偏序。
- `G`：守卫（gate / budget / concurrency / permission）。
- `κ`：当前步骤的线性所有权凭证。
- `E`：事件 / 提交日志。

| | `W` | `≤` | `G` | `κ` | `E` |
|---|---|---|---|---|---|
| **Orca** | Task + Dispatch | Task DAG | gate、dispatch 活跃 | `dispatchId` | Run mailbox |
| **Multica** | Issue | `blocked_by` | blockers、并发上限、squad 路由 | assignee + run | execution log |
| **Paperclip** | Issue / Task | blockers、org chart | 预算、审批、pool eligibility | `claimEpoch + claimToken` | issue events |
| **T3 Code** | Thread + Run | delegation tree | permission mode、provider | parent thread / run | event-sourced journal |
| **DeerFlow** | Coordinator Task / Worker Run | `depends_on` / child task DAG | capacity / quota / deps | execution epoch + current decision | coordination ledger |
| **LoopForge** | LOOP node / run | LOOP DAG | join rule / human gate / runner lease | generation + current attempt | run events / route.decided |

- Orca 的 `κ` 是 dispatch：`worker_done` 必须来自当前 dispatch。
- Multica 的 `κ` 是 assignee + run：issue 被谁接、在哪个 run 里执行。
- Paperclip 的 `κ` 是 epoch + token：lease 是真正可过期的线性凭证。
- T3 的 `κ` 是父 thread / provider turn：subagent 的权限与取消都挂在父 thread 上。
- DeerFlow 的 `κ` 分两层：lead 侧是 capacity slot + delegation identity，
  Gateway 侧是 execution epoch + current decision。
- LoopForge 的 `κ` 是 run generation + 节点 attempt：generation 由 `bumpGeneration` 推进，旧 generation 的结果不能提交，
  失败还必须匹配当前 attempt。

---

## 3. 三种函数式读法

### 3.1 带线性凭证的守卫状态单子（主读法）

普通状态单子是 `S → S × A`；编排是：

```text
S → Option (S × A × K)
```

`claim` 消耗「ready」并产生一个 `K`；`complete/expire` 消耗 `K`。
`K` 不可复制、不可丢弃而不处理——这是线性类型 / 会话类型的直觉：

- Orca：`dispatchId`
- Multica：`assignee / runId`
- Paperclip：`claimEpoch + claimToken`
- T3：`parent thread + run`
- DeerFlow：`capacity slot + delegation identity` / `execution epoch + decision`
- LoopForge：`run generation + attempt`

「完成必须可归属」就是：**没有当前 `K`，`complete` 返回 `none`**。
`stale_*`、`worker_done_once`、`single_assignee_after_claim` 都是这条线性律的实例。

### 3.2 分隔续延（delimited continuations）

把每个工作单元看成一个被挂起的续延：

- `delegate`：捕获父 thread 的续延，启动子 thread。
- `worker_done` / `issue done`：恢复父续延。
- `ask` / `gate`：把当前续延挂起，等待一个决议。
- `cancel`：丢弃续延，并按规则回收资源。

六个系统的差别是「续延用什么命名、在哪里恢复」：

- Orca：续延绑在 Run inbox 上，用 message 恢复。
- Multica：续延绑在 issue 上，用 assignee/run 恢复。
- Paperclip：续延绑在 lease 上，用 epoch+token 恢复，过期就丢弃。
- T3：续延绑在 thread 树上，父 stop 通过 `stopSubtree` 递归丢弃整棵子树，且不碰无关线程。
- DeerFlow：续延绑在 execution epoch 与当前 decision 上，取消推进 epoch 使旧续延失效。
- LoopForge：续延绑在 LOOP 节点的 generation/attempt 上；人工门禁挂起，
  打回上游会重建后缀，从指定节点重跑会恢复被取消的并行分支。

这解释了 Paperclip 的 `claimEpoch`：它是续延的版本号，防止旧续延恢复新状态。

### 3.3 Workflow Petri net

也可以读成带 token 的 Petri 网：

- place：`ready`、`running`、`blocked`、`completed`、`gate`、`budget`、`lease`。
- transition：`claim`、`complete`、`expire`、`resolve-gate`。
- token：work item + 线性 lease。

Petri 网擅长表达「并发 + 资源 + 守卫」；Lean 模型是它的一个简化转移系统，
event journal 就是 firing sequence 的线性化记录。

---

## 4. 与单 agent 框架的关系

前面六个 harness 是**层内**的（含 goose 的 oi-kit 状态机与 permission inspector）：

$$
s_{n+1} = \delta(s_n,\ \pi(\mathrm{get}(\mathrm{adopt}(s_n))))
$$

六个编排系统是**层间**的：

```text
Orchestrator = schedule ∘ admit ∘ own ∘ commit
```

- `schedule`：从偏序的 ready 集合里选一个工作单元。
- `admit`：应用依赖、gate、预算、并发、权限等守卫。
- `own`：铸造 / 校验线性凭证。
- `commit`：写事件、恢复续延、触发下一步。

所以：

> **单 agent harness 决定「一个 agent 怎么走下一步」；
> 编排决定「哪个 agent 有资格在什么时候走哪一步」。**

两者共享同一个 `step` 形状：前者的 `A` 是工具调用，后者的 `A` 是调度命令。

---

## 5. 为什么它们「各说各好」

因为每个系统把守卫放在了不同层：

- **Orca**：dispatch 为中心——适合 coordinator/worker 并行、强完成归属。
- **Multica**：issue/团队为中心——适合人类和 agent 共板、按 blocker 排队。
- **Paperclip**：公司治理为中心——适合长期自治、预算/审批/org chart。
- **T3 Code**：provider/控制平面为中心——适合多 CLI、跨机器、随时切换模型。
- **DeerFlow**：lead + durable coordination 为中心——适合把容量、配额和持久 task 树分开。
- **LoopForge**：LOOP 图与人工交付门禁为中心——适合固定阶段、条件路由、人工签收和可重跑交付。

它们不是六个竞争答案，而是同一个 `(W, ≤, G, κ, E)` 在「工作单元粒度、凭证形态、
提交语义」上的六个特殊解。基准分数只说明某个解在某个负载下更好，不改变这个结构关系。

把编排与单 agent 再统一成同一个递归 `System` 的视角见
[unified-view.md](unified-view.md)。

---

## 6. Lean 对应

| 统一概念 | Lean 位置 |
|---|---|
| `ready` 守卫 | `Harness.Orchestration.Task.canClaim`、`Dag.ready` |
| 线性凭证 claim | `Task.claim`、`claim_epoch_inc`、`claim_sets_assignee` |
| stale 凭证拒绝 | `complete_stale_epoch`、`complete_stale_token`、`complete_once` |
| lease 过期回收 | `expire_requeue`、`expire_poison` |
| gate 首个决议 | `gate_first_wins`、`gate_conflict_rejected` |
| 队列互斥 | `assigned_elsewhere_not_eligible`、`blocked_not_eligible` |
| 权限单调 | `Grant.le`、`child_permission_subset` |
| 预算准入 | `over_budget_not_admitted` |
| handoff 上界 | `handoff_history_le_cap` |
| 提交后生效 | `commit_acked`、`apply_effect_requires_commit` |

具体实例：

- Orca：`worker_done_once`、`stale_dispatch_rejected`、`peek_unchanged_after_check`
- Multica：`unresolved_blocker_not_ready`、`all_blockers_resolved_ready`、`at_cap_no_dispatch`、`dispatch_routes_to_target`
- Paperclip：`assigned_not_pool_eligible`、`stale_epoch_rejected`、`expire_poison`、`claim_expires_exactly`、
  `single_assignee_after_claim`
- T3 Code：`delegated_permission_subset`、`stopSubtree`、`stop_parent_and_child`、
  `t3_ack_after_commit`、`run_completed_checkpoint_pending`
- DeerFlow：`Capacity.admit_wf`、`total_cap_exhausted`、`submit_rejects_invalid`、`submit_same_idempotent`、
  `root_success_requires_all`、`cancel_fences_old_epoch`
- LoopForge：`acyclic_has_topoRank`、`routing_never_dead_ends`、
  `classify_skip_of_allSuccess_skipped`、`reset_preserves_strict_ancestor`、
  `stale_failure_rejected`、`expire_fences_old_owner`；
  统一实例 `loopForgeSystem`、`loopForgeWorkflowSystem`、`loopForge_runWith_definition`；
  并行调度 `LoopForgeScheduler.lean` 的 `loopAsync`、`runSchedule_status_untouched`、
  `runSchedule_wf`、`runStep_start_ready`、`readiness_ready_has_selected`

---

## 7. 边界

- 这是**结构视角**，不证明任何一个系统在所有负载下更优；基准是经验结论。
- `Dag` 证明「ready 的依赖都已完成」与有限无环 DAG 的拓扑 ranking 存在；
  没有实现各系统 `validateDAG` / Kahn 拓扑排序的具体算法。
- 没有形式化真实数据库事务、HTTP 幂等、cron 时区、远程网络、进程信号。
- leader election、org chart 的传递闭包、三层预算结算、CAS label 冲突、
  plugin lifecycle 未建模。
