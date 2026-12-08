# 第三方分析

这里放的是七个被调研 harness 的**独立 Lean 4 证明**，不属于通用框架本身：

- `FreeHand.lean` — microsoft/FreeHand
- `Pi.lean` — earendil-works/pi
- `Dsh.lean` — deepseek-ai/deepseek-harness
- `Codex.lean` — openai/codex
- `ZCode.lean` — zai-org/ZCode
- `Goose.lean` — aaif-goose/goose（oi-kit 状态机、permission 模式、approval、extensions、subagent 隔离）
- `Harness2.lean` — google-research/harness2（预算恒等式、editable surface、proposal fallback、selection/judge 分离、library 隔离）

每个文件保留该 harness 自己的状态、机制与领域定理。通用框架在 `Harness/Framework.lean`，
接入桥在 `Harness/Adapters/`。

目录名使用 ASCII `ThirdPartyAnalysis` 是为了让 Lean 模块名合法；中文标题即“第三方分析”。

## 构建

这些文件由根 `Harness.lean` 导入，`lake build` 会一并编译。

```bash
lake build
```

## 编排

`Orchestration/` 放六个 agent 编排系统的设计证明：

- `Orca.lean` — Run / Task / Dispatch / gate / mailbox
- `Multica.lean` — issue / blocker / squad leader / autopilot / concurrency
- `Paperclip.lean` — push vs pull、fenced TTL lease、poison pill、预算/审批
- `T3Code.lean` — delegate_task、权限继承、停止级联、event source、handoff 预算
- `DeerFlow.lean` — lead/subagent 容量、delegation ledger、durable batch 依赖、取消围栏
- `LoopForge.lean` — LOOP DAG、条件路由/汇合、rejectTo 返工、attempt 围栏、runner 租约
- `LoopForgeSystem.lean` — LoopForge run 的统一 `System` 实例与 human-gate 恢复
- `LoopForgeScheduler.lean` — 并行分支的异步调度与未选中分支非干扰

总说明见 [Orchestration/README.md](Orchestration/README.md)。
