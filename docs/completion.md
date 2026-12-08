# 统一理论：整体证明清单

## 0. “完成”的范围

这里的“完成”指：

> **在已声明的抽象模型内，每个关键性质都有 Lean 定理，且 `lake build` 通过、无 `sorry`。**

不指：

- Rust/TS 实现与 Lean 模型的抽取/验证；
- 真实数据库、网络、UI、模型行为；
- 真实线程调度与取消竞态；
- 性能/基准/提示词质量。

这些是模型边界，不是遗漏定理。

## 1. 核心语义

| 文件 | 内容 | 关键定理 |
|---|---|---|
| `Harness/Unified.lean` | `System`、tick、run | `run_zero`、`run_succ`、`run_halted` |
| `Harness/WorkflowSystem.lean` | workflow-as-data、外部恢复、`runWith` | `runWith_waiting_some`、`runWith_halt`、`resume_only_waiting`、`runWith_definition` |
| `Harness/Calculus.lean` | trace、refinement、bisimulation、invariant | `Trace.run_eq`、`run_trace`、`Bisim.trace_left`、`Bisim.trace_left_rel`、`Bisim.trace_right_rel`、`Bisim.trans`、`invariant_of_step_preserves` |
| `Harness/Composition.lean` | lockstep product、halting 对齐的 syncProduct | `productStep_guard`、`product_halt`（任一侧 halt 即停）、`syncProductStep_post_halt_eq`、`syncProduct_tick_fst/snd`、`syncProduct_trace_fst/snd` |
| `Harness/Security.lean` | 标签 scope 非干扰 | `low_noninterference`、`high_noninterference`、`dynamic_low_untouched`、`DynamicRun`、`DynamicRun.low_untouched`、`DynamicRun.low_label`、`DynamicRun.append` |
| `Harness/Cancel.lean` | 取消/错误状态机 | `cancel_linearizes`、`running_request_ack_cancelled`、`running_fail_failed`、`cancelled_run_cons`、`failed_run_cons`、`cancelled_terminal`、`failed_terminal` |
| `Harness/Transaction.lean` | 日志幂等、隔离、恢复 | `apply_idempotent`、`mem_applied_apply`、`apply_dup_id`、`recover_only_committed`、`recover_idempotent`、`recover_append`、`recover_sublist` |
| `Harness/Linearizability.lean` | 历史、顺序链、线性化 | `linearizable_nil`、`linearizable_singleton`、`chain_to_linearizable`、`Chain.append`、`linearizable_perm`、`linearizable_append` |
| `Harness/Scheduler.lean` | 调度器/交错 API | `fair_liveness`、`round_robin_fair`、`round_robin_liveness`、`scheduler_bisim_runN` |
| `Harness/Implementation.lean` | run/trace/action-log refinement | `TraceRefines`、`TraceRefinesFrom`、`traceRefinesFrom_refl`、`traceRefinesFrom_trans_eq`、`RelComp`、`traceRefinesFrom_trans`、`bisim_traceRefinesFrom`、`bisim_traceRefinesFrom_both`、`ActionRefines`、`actionLog_eq_of_trace_eq`、`traceRefines_trans`、`actionRefines_trans` |
| `Harness/Async.lean` | 异步交错、非干扰、公平、取消、命令 trace；共享状态 `SharedAsyncSystem` | `stepCmd`、`AsyncTrace`、`runTrace_trace`、`run_untouched_set`、`AsyncBisimCmd`、`AsyncBisimCmd.step_forward`、`AsyncBisimCmd.toBisim`、`round_robin_infinite`、`roundRobin_infinitelyOften`、`roundRobin_strongFair`、`run_untouched`、`fair_schedule_reaches`、`cancelled_step_none`、`SharedAsyncSystem.stepWith_local_other`、`runWith_local_untouched`、`stepWith_guard` |
| `Harness/Persistence.lean` | event log、action log、replay、快照、compact | `Trace.actionLog_eq`、`actionLog_append`、`replay_snapshot`、`replay_compact` |
| `Harness/WaitGraph.lean` | wait-for graph 无环 | `ranked_no_cycle`、`no_two_way_edge` |
| `Harness/Dag.lean` | DAG 拓扑 ranking 与显式拓扑列表 | `acyclic_has_topoRank`、`topoOrder`、`topoOrder_perm`、`topoOrder_length`、`topoOrder_nodup`、`mem_topoOrder`、`topo_topoOrder`、`acyclic_has_topoOrder` |

## 2. 插件与生命周期

| 内容 | 定理 |
|---|---|
| exact/compensating/irreversible | `exact_unload_restored`、`compensating_unload_compensated`、`plugin_compensating_unload`、`irreversible_unload_never_restored` |
| Ledger LIFO | `Ledger.revert_exact` |
| 嵌套插件 | `NestedPlugin.revert_exact`、`exact_unload` |
| 生命周期状态机 | `disposed_cannot_activate`、`active_cannot_start` |
| handler | `chain_block_head`、`chain_modify_head` |
| reactive 激活 | `activate_some_requires` |
| 启动/停止顺序 | `startOrder_node`、`stopOrder_node`、`stopOrder_eq_reverse_startOrder`、`startTrace_node`、`stopTrace_node` |
| 子先父后 dispose | `dispose_blocked_by_active_left/right` |
| 实际树启动/停止 | `RuntimeTree.start`、`RuntimeTree.stop`、`start_leaf_active`、`start_allActive`、`stop_allDisposed` |

## 3. 任务与业务状态

| 内容 | 定理 |
|---|---|
| 状态枚举 | `WorkStatus.mem_all`、`WorkStatus.all_reachable`、`DecisionStage.mem_all`、`DecisionStage.all_reachable` |
| 状态可达 | `reachable_pending` … `reachable_revoked` |
| 并发组原子启动 | `startAll_some_all_running` |
| 分叉合并 | `join_requires_all_branches`、`failed_branch_blocks_join`、`joinDone_join_status`、`join_some_of_ready`、`join_some_join_status`、`join_some_dag` |
| 失败/重试 | `fail_enters_retry_or_failed`、`fail_requires_running`、`fail_failed_iff`、`fail_increments_attempts`、`fail_then_retry_attempts`、`fail_then_retry_running`、`WorkTask.failRetry`、`failRetry_status`、`failRetry_attempts`、`failRetry_failed_none`、`failRetry_succeeded_none`、`retry_requires_retrying`、`retry_enters_running`、`retry_preserves_attempts`、`retry_increments_epoch` |
| 裁决 | `accept_requires_arbitrating`、`decision_step_revision_monotone`、`decision_run_revision_monotone`、`investigate_preserves_revision`、`plan_preserves_revision`、`arbitrate_preserves_revision`、`accept_increments_revision`、`reject_increments_revision`、`revoke_increments_revision`、`accept_revision_gt`、`reject_revision_gt`、`revoke_revision_gt`、`reject_after_accept_none` |

## 4. 资源竞态

| 内容 | 定理 |
|---|---|
| 独占竞态 | `exclusive_race_no_two_winners` |
| 不可重入 | `holder_cannot_acquire` |
| 释放转移 | `release_transfers_to_head` |
| N-slot 容量 | `admit_wf`、`release_wf`、`grantHead_wf`、`request_granted_wf`、`request_queued_wf`、`service_wf`、`service_progress`、`serviceAny_progress`、`serviceAny_empties_single`、`serviceAny_waiters_empty`、`serviceAny_holders_nonempty`、`serviceAny_none_holders_empty`、`serviceAny_some_of_holders`、`serviceAny_some_of_waiters_nonempty`、`release_capacity`、`service_capacity`、`serviceAny_capacity`、`Pool.drain`、`drain_waiters_empty`、`drain_wf`、`drain_capacity`；不变量 `wf_length_le_capacity`、`wf_holders_nodup`、`wf_waiters_nodup`、`wf_disjoint` |
| 队首服务 | `grantHead_serves`、`grantHead_progress`、`release_service_progress` |
| 有序获取无死锁 | `ordered_no_two_way_deadlock` |
| wait-for graph 无环 | `ranked_no_cycle` |

## 5. 明确的外部边界

- 没有 Rust/TS 抽取；
- 没有真实并发线程/取消竞态；
- 没有完整 security noninterference；
- 没有模型输出质量/性能证明；
- 没有 UI/DB/网络协议。

## 6. 验证

- `lake build`：103 jobs
- `grep -RIn "sorry" Harness ThirdPartyAnalysis`：无结果
- 新增：trace↔run、异步命令 trace、资源请求/服务、join 动作、实际树启动/停止、能力守卫、
  plugin unload 分类、Task.expire 状态守卫、board 状态相关 policy 与终态 halt、
  Lock/Pool 去重与不变量、WorkflowSystem、LoopForge 统一实例、goose 状态机/permission/approval 与 System/WorkflowSystem、Harness² 预算/selection 分离与 System/WorkflowSystem
