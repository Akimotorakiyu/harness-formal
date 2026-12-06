# 第三方分析

这里放的是五个被调研 harness 的**独立 Lean 4 证明**，不属于通用框架本身：

- `FreeHand.lean` — microsoft/FreeHand
- `Pi.lean` — earendil-works/pi
- `Dsh.lean` — deepseek-ai/deepseek-harness
- `Codex.lean` — openai/codex
- `ZCode.lean` — zai-org/ZCode

每个文件保留该 harness 自己的状态、机制与领域定理。通用框架在 `Harness/Framework.lean`，
接入桥在 `Harness/Adapters/`。

目录名使用 ASCII `ThirdPartyAnalysis` 是为了让 Lean 模块名合法；中文标题即“第三方分析”。

## 构建

这些文件由根 `Harness.lean` 导入，`lake build` 会一并编译。

```bash
lake build
```
