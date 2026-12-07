# 编排调研证明

这里放六个 agent 编排系统的独立 Lean 4 证明，以及它们的总说明与统一视角。
通用编排组件仍在 `Harness/Orchestration.lean`；本目录只放第三方系统的领域证明。

## 系统

- `Orca.lean` — Run / Task / Dispatch / gate / mailbox
- `Multica.lean` — issue / blocker / squad leader / autopilot / concurrency
- `Paperclip.lean` — push vs pull、fenced TTL lease、poison pill、预算/审批
- `T3Code.lean` — delegate_task、权限继承、停止级联、event source、handoff 预算
- `DeerFlow.lean` — lead/subagent 容量、delegation ledger、durable batch 依赖、取消围栏
- `LoopForge.lean` — LOOP DAG、条件路由/汇合、rejectTo 返工、attempt 围栏、runner 租约
- `LoopForgeSystem.lean` — 把 LoopForge run 装配成 `Harness.Unified.System` + `WorkflowSystem`
- `LoopForgeScheduler.lean` — 并行分支的 `SharedAsyncSystem` 调度与非干扰

## 文档

- [OVERVIEW.md](OVERVIEW.md) — 六个系统的形式化与边界
- [SYNTHESIS.md](SYNTHESIS.md) — 统一编排视角

## 构建

这些文件通过 `ThirdPartyAnalysis/Orchestration.lean` 聚合，并由根 `Harness.lean` 导入。

```bash
lake build
```
