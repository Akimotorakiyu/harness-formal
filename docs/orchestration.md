# Agent 编排：五个系统的形式化

本文件说明 `Harness/Orchestration.lean` 的通用编排组件，以及五个系统如何接入。
它们都回答同一个问题：**谁在什么时候可以开始、继续、完成或取消一项工作。**

统一视角见 [orchestration-synthesis.md](orchestration-synthesis.md)：
编排是「偏序工作集上的、带线性凭证与事件提交的守卫式状态转移」。

## 1. 通用组件

| 组件 | 作用 | 关键定理 |
|---|---|---|
| `Task` | claim / complete / expire 生命周期 | `claim_requires_ready`、`complete_stale_epoch`、`complete_once`、`expire_poison` |
| `Dag` | 依赖就绪 | `ready_requires_dep_done`、`ready_task_member` |
| `Gate` | 决策门 | `gate_first_wins`、`gate_same_idempotent`、`gate_conflict_rejected` |
| `Queue` | ready / blocked / assigned 互斥 | `assigned_elsewhere_not_eligible`、`blocked_not_eligible` |
| `Grant` | 子权限 ≤ 父权限 | `grant_le_refl`、`grant_le_trans`、`child_permission_subset` |
| `Budget` | 预算准入 | `over_budget_not_admitted`、`under_budget_admitted` |
| `handoff` | 历史转移预算 | `handoff_history_le_cap`、`handoff_prompt_unchanged` |
| `Journal` | 事件先提交后生效 | `commit_acked`、`apply_effect_requires_commit`、`ack_implies_committed` |

Task 的 fencing 由 `epoch + token` 组成：claim 时二者递增；complete 必须同时匹配；
stale 写回返回 `none`。租约到期递增 epoch，未到 `maxAttempts` 回到 ready，否则 blocked。

## 2. Orca

**文件**：`ThirdPartyAnalysis/Orchestration/Orca.lean`

Orca 的模型是 **Run（namespace + coordinator inbox）→ Task → Dispatch（一次尝试）**，
加上 **Message** 和 **Decision gate**。worker 通过 `worker_done` 报告，completion 权威
来自当前 dispatch。

形式化：

- `dispatchTask` 只在 `Task.canClaim` 成立时创建，结果状态 `claimed`
  （`dispatch_requires_ready`）。
- `workerDone` 只接受当前活跃、未报告过的 dispatch；第二次返回 `none`
  （`worker_done_once`）。
- 过期/不活跃 dispatch 被拒绝（`stale_dispatch_rejected`、`inactive_dispatch_rejected`）。
- 没有 `worker_done` 的退出按 `maxAttempts` 回到 ready 或 failed
  （`exit_without_report_fails_task`）。
- 消息 FIFO：`check` 取队首，原邮箱的 peek 仍看到队首
  （`check_fifo`、`peek_unchanged_after_check`）。
- gate 第一个决议生效，冲突拒绝（`gate_first_resolution`、`gate_conflict`）。
- 无退出证据 `stop` 不结算；`abandon` 只 fence 不杀进程
  （`stop_unknown_keeps_alive`、`abandon_does_not_kill`）。

**边界**：没有形式化 Run 的嵌套 coordinator、group address、远程 host 选择与
`worker_done` 的 outcome 语义；dispatch 的进程状态只建模为布尔。

## 3. Multica

**文件**：`ThirdPartyAnalysis/Orchestration/Multica.lean`

Multica 把 issue 当工作单元：assignee 或 squad leader 接单，`blocked_by` 形成依赖，
autopilot 负责 trigger → run → dispatch，daemon 在自有 runtime 上拉起 agent CLI。

形式化：

- backlog 不 ready（`backlog_not_ready`）。
- 未完成 blocker 阻止 ready（`unresolved_blocker_not_ready`）；全部解决后才 ready
  （`all_blockers_resolved_ready`）。
- squad 的 autopilot 路由到 leader（`squad_routes_to_leader`、
  `autopilot_squad_targets_leader`）。
- autopilot 被拒绝/不活跃时不 dispatch（`skipped_no_dispatch`、`inactive_no_dispatch`）。
- 并发上限阻止继续 dispatch（`at_cap_not_admitted`）。
- steering 进入当前 run，不新建 run（`steer_keeps_run_id`、`steer_appends_current_run`）。

**边界**：没有形式化 webhook 幂等、schedule 时区、squad leader 的权限/可见性、
`max_concurrent_tasks` 的 1–50 校验、依赖环检测算法。

## 4. Paperclip

**文件**：`ThirdPartyAnalysis/Orchestration/Paperclip.lean`

Paperclip 是「AI 公司的控制平面」：org chart、heartbeats、push assignment 与
pull pool 共存，pull 使用 **fenced TTL lease**（`claimEpoch + claimToken`），
并带 poison-pill 熔断、预算与审批。

形式化：

- 有 assignee 的任务不会被 pool claim 抢走（`assigned_not_pool_eligible`）。
- blocked、超预算、未通过审批 gate、已有 lease 的任务都不可 claim
  （`blocked_not_eligible`、`over_budget_not_eligible`、
  `gate_unresolved_not_eligible`、`lease_held_not_eligible`）。
- claim 设置单一 assignee 与 claimed 状态（`claim_sets_assignee`、
  `claim_sets_claimed`）。
- stale epoch / stale token / 过期 lease 的写回 fail closed
  （`stale_epoch_rejected`、`stale_token_rejected`、`expired_rejected`）。
- 到期未超过 `maxAttempts` 回到 ready，否则 blocked
  （`expire_requeues`、`expire_poison`）。
- claim 后其他 agent 不能再次 pool claim（`single_assignee_after_claim`）。

**边界**：没有形式化 PostgreSQL `SKIP LOCKED`、CAS labels、heartbeat 调度、
公司/项目/agent 三层预算的结算、审批 UI、plugin lifecycle。

## 5. T3 Code

**文件**：`ThirdPartyAnalysis/Orchestration/T3Code.lean`

T3 Code 是「coding agents 的控制平面」：thread 为中心，`delegate_task` 派生子 agent，
provider 可切换，event-sourced orchestrator 先提交 event 再执行 effect。

形式化：

- delegated subagent 的权限不得超过父 thread（`delegated_permission_subset`、
  `delegated_permission_read`）。
- 父线程停止时，取消集合中的父/子都被标记 stopped
  （`stop_parent_and_child`）。
- ack 表示 command 已提交（`t3_ack_after_commit`）；effect 必须在 commit 之后
  （`t3_effect_requires_commit`）。
- provider turn 结束（run completed）可以先于 checkpoint 提交
  （`run_completed_checkpoint_pending`）。
- handoff 历史 ≤ cap，新 prompt 不被历史预算截断
  （`handoff_within_cap`、`handoff_preserves_new_prompt`）。

**边界**：没有形式化 provider-native subagent、linked machine 远程执行、
checkpoint 的 Git ref 实现、持久化 projection、outbox 的恢复语义。


## 6. DeerFlow

**文件**：`ThirdPartyAnalysis/Orchestration/DeerFlow.lean`

DeerFlow 2.0 的编排分两层：

- **Lead → subagents**：`SubagentExecutionCapacity` 用 running/queue 做准入；
  `SubagentLimitMiddleware` 同时限制单响应并发与 per-run 总量；
  delegation ledger 以 `run + call id + AIMessage` 为身份，避免复用 call id 时误去重。
- **Durable coordination**：batch `depends_on` 只允许 batch 内 key、无环；
  Coordinator decision 限制 1–8 个任务、依赖必须指向更早的 key；
  已接受的 decision 幂等且不可改；当前 decision 的所有子任务成功，根任务才成功；
  取消推进 execution epoch，旧 epoch 的完成被拒绝。

关键定理：

- `Capacity.admit_wf` / `Capacity.release_fifo`：准入后 running/queue 仍在上限内，释放先转给队首 waiter。
- `total_cap_exhausted`：per-run 总配额耗尽后，截断结果为空。
- `same_call_different_dispatch_distinct`：同一 call id 的不同 AIMessage 是两次 delegation。
- `failed_dep_not_ready`：失败依赖阻止 batch item 就绪。
- `decision_no_self_dependency`：Coordinator 计划内不允许自依赖。
- `submit_same_idempotent` / `submit_different_conflict`：已接受 decision 幂等且不可改。
- `root_success_requires_all`：根任务成功要求当前 decision 的所有子任务成功。
- `cancel_fences_old_epoch`：取消后旧 epoch 的完成被拒绝。
- `completed_has_no_error` / `noncompleted_has_no_result`：状态契约的终态字段约束。

## 7. 五者对照

| | Orca | Multica | Paperclip | T3 Code | DeerFlow |
|---|---|---|---|---|---|
| 工作单元 | Task + Dispatch | Issue | Issue / Task | Thread + Run | Coordinator Task / Worker Run |
| 路由 | coordinator / Run | assignee / squad leader | org chart + push/pull | parent thread / delegate | coordinator decision / worker assignment |
| 依赖 | Task DAG | `blocked_by` | blockers / `--needs` | delegation tree | `depends_on` / child task DAG |
| 并发控制 | dispatch 权限 | runtime + max concurrent tasks | fenced TTL lease + pool | thread/provider | capacity queue + execution epoch |
| 完成权威 | active dispatch | assignee run | lease token + assignee | provider turn | all current-decision children succeed |
| 决策 | gate | autopilot admission | approval gate | permission mode | Coordinator 1–8 task plan |
| 取消 | dispatch/stop | run cancellation | pause holds | parent stop cascade | subtree fence + epoch advance |
| 事件 | Run mailbox | execution log | issue events | event-sourced orchestrator | coordination task/execution ledger |

共同结论：

- **开始不是无条件的**：依赖、gate、预算、并发、租约至少一层会阻止。
- **完成必须可归属**：Orca 用 dispatch，Multica 用 assignee/run，Paperclip 用 epoch+token，
  T3 用 parent/provider turn，DeerFlow 用 execution epoch + 当前 decision。
- **取消/失败必须可回收**：Orca 的 dispatch 失败回 ready，Multica 的 blocker 解除后重新入队，
  Paperclip 的 lease 到期 requeue 或 poison-pill，T3 的 stop 级联，DeerFlow 取消推进 epoch
  并 fence 旧执行。

## 8. 证明边界

- 没有形式化真实数据库事务、HTTP 幂等键、cron 时区、远程网络、进程信号。
- 没有构造任务 DAG 的显式拓扑列表；`Dag.acyclic_has_topoRank` 只给出拓扑 ranking。
- 没有形式化 leader election、org chart 的权限继承传递闭包、预算结算公式。
- 没有把五个系统的 UI/CLI 协议映射到模型；模型只覆盖编排决策的核心状态机。
