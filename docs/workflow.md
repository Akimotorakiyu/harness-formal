# 任务/业务状态机：分叉合并、并发组、重试、裁决

## 0. 范围

前面的文件证明 harness / plugin 框架本身。本文件证明一个**业务任务**的状态性质：

- 任务分叉、分支、合并；
- 任务之间是 DAG；
- “必须同时执行”的并发组原子启动；
- 失败、重试、耗尽；
- 调研 → 方案 → 裁决 → 接受/拒绝/撤销；
- 状态与合法转移的完备性。

形式化文件：`Harness/Workflow.lean`。

不覆盖真实调度器、网络、数据库、人工审批 UI。

## 1. 单任务状态机

```lean
inductive WorkStatus
  | pending | ready | running | retrying | waiting
  | succeeded | failed | blocked | cancelled | rejected
```

转移：

```text
pending --activate--> ready
ready   --start----> running
running --succeed--> succeeded
running --fail-----> retrying | failed
retrying --retry---> running
ready   --block----> blocked
blocked --unblock--> ready
ready/running --wait--> waiting
ready/blocked/waiting --reject--> rejected
pending/ready/running/retrying/blocked --cancel--> cancelled
```

关键定理：

- `WorkTask.step_status_mem`：转移后的状态仍在枚举里；
- `start_enters_running`：start 一定进入 running；
- `fail_enters_retry_or_failed`：失败只进入 retrying 或 failed；
- `retry_requires_retrying`：只有 retrying 能 retry；
- `retry_increments_epoch`：retry 推进 epoch；
- `succeeded_cannot_restart`：succeeded 不能再 start/succeed/retry；
- `cancelled_cannot_start`、`rejected_cannot_start`：终态不能重启。

## 2. “必须同时执行”的并发组

```lean
structure WorkGroup where
  tasks : List WorkTask
```

`WorkGroup.startAll` 是原子的：

- 所有任务 `ready` → 全部进入 `running`；
- 否则返回 `none`，不会部分启动。

已证：

- `startAll_some_all_running`：成功启动时，旧任务全 ready、新任务全 running；
- `startAll_none_iff_not_all_ready`：失败 iff 不是全部 ready。

## 3. 分叉 / 合并与 DAG

```lean
structure ForkJoin where
  fork : TaskId
  branches : List TaskId
  join : TaskId

structure TaskGraph where
  dag : Dag
  task : TaskId → WorkTask
```

`joinReady` 要求两件事同时成立：

```text
DAG 认为 join ready
并且
所有分支任务都 succeeded
```

已证：

- `join_requires_dag_ready`；
- `join_requires_all_branches`；
- `failed_branch_blocks_join`：任一分支 failed，join 不就绪；
- `cancelled_branch_blocks_join`：任一分支 cancelled，join 不就绪。

这保证“分叉后必须所有分支完成才能合并”，且合并仍受 DAG 依赖约束。

## 4. 失败、重试、耗尽

`WorkTask.step .fail` 根据 `attempts` 与 `maxAttempts` 分流：

- 未到上限：`running -> retrying`；
- 到达上限：`running -> failed`。

`retry` 只能从 `retrying` 发起，并推进 `epoch`。

已证：

- `fail_enters_retry_or_failed`；
- `retry_requires_retrying`；
- `retry_increments_epoch`；
- `reachable_retrying`、`reachable_failed`。

## 5. 调研、方案、裁决、撤销、拒绝

```lean
inductive DecisionStage
  | proposed | investigating | planned | arbitrating
  | accepted | rejected | revoked
```

```text
proposed --investigate--> investigating
investigating --plan--> planned
planned --arbitrate--> arbitrating
arbitrating --accept--> accepted
proposed/investigating/planned/arbitrating --reject--> rejected
accepted/arbitrating --revoke--> revoked
```

已证：

- `accept_requires_arbitrating`；
- `reject_after_accept_none`：接受后不能再拒绝；
- `accept_after_reject_none`：拒绝后不能再接受；
- `revoke_after_reject_none`：拒绝后不能撤销；
- `revoke_after_accept`：接受后撤销进入 revoked；
- `decision_step_stage_mem`：转移后的 stage 仍在枚举里。

## 6. 完备性

### 状态枚举完备

- `WorkStatus.mem_all`：所有 `WorkStatus` 构造子都在 `WorkStatus.all` 中；
- `DecisionStage.mem_all`：所有 `DecisionStage` 构造子都在 `DecisionStage.all` 中；
- `WorkAction.mem_all`、`DecisionAction.mem_all`：动作枚举完备。

### 转移封闭

- `WorkTask.step_status_mem`：任何成功转移都落在已声明状态中；
- `decision_step_stage_mem`：任何决策转移都落在已声明 stage 中。

### 状态可达

给出了每个业务状态的具体动作序列：

- `reachable_pending`
- `reachable_ready`
- `reachable_running`
- `reachable_retrying`
- `reachable_waiting`
- `reachable_succeeded`
- `reachable_failed`
- `reachable_blocked`
- `reachable_cancelled`
- `reachable_rejected`

决策阶段：

- `reachable_proposed`
- `reachable_investigating`
- `reachable_planned`
- `reachable_arbitrating`
- `reachable_accepted`
- `reachable_decision_rejected`
- `reachable_revoked`

因此不是“只写了几个状态”，而是每个状态都有构造路径，并且所有转移都封闭在枚举内。

## 7. 边界

- DAG 是静态的，任务图运行时不增删节点；
- 并发组是“同时启动”的原子模型，不含真实线程调度；
- 重试策略是固定 attempts/maxAttempts，不含指数退避/抖动；
- 裁决状态机不包含多人投票、权限和 UI；
- 没有对“任务结果内容”的正确性建模，只建模状态与转移。
