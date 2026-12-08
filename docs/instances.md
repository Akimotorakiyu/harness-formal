# 实例映射与定理索引

本文件说明七个 harness 如何接入 `Harness/Framework.lean`。`ThirdPartyAnalysis/`（第三方分析）
保留七个 harness 的独立领域证明；`Adapters/` 只做类型映射和契约实例化。

---

## 1. FreeHand

**领域证明**：`ThirdPartyAnalysis/FreeHand.lean`  
**适配层**：`Harness/Adapters/FreeHand.lean`  
**接入组件**：`Lens`、`MonotoneStep`

### Lens

```lean
def contextLens : Harness.Lens FreeHand.State FreeHand.Transcript
```

- `get s = s.items`
- `put s t = { s with items := t }`
- 两条 lens 律均由 `rfl` 成立。

对应 FreeHand 的机制：模型编辑 `transcript.json`，`load_transcript_if_edited` 采用其内容。
适配层不证明「模型一定编辑」；它证明「一旦采用，写回律成立」。

### MonotoneStep

```lean
def monotone (cfg) (elapsed) : Harness.MonotoneStep FreeHand.State FreeHand.Reply
```

字段来自 FreeHand 已有定理：

- `turn_mono := FreeHand.step_turn_ge`
- `turn_le := FreeHand.step_turn_le`
- `cost_mono := FreeHand.step_cost_ge`

框架定理的直接实例：

- `FreeHandFramework.fuel_turn_bound` ← `Harness.MonotoneStep.run_turn_le`
- `FreeHandFramework.fuel_cost_monotone` ← `Harness.MonotoneStep.run_cost_ge`

### 领域定理（保留在 ThirdPartyAnalysis）

- `FreeHand.applyEdit_take` / `applyEdit_drop`：模型编辑前缀 + 框架尾部。
- `FreeHand.tokens_prune_le`：裁剪不增 token。
- `FreeHand.step_done` / `run_halted`：终止条件。
- `FreeHand.step_over_turns_eq` / `step_over_cost_eq`：预算停止。

---

## 2. Pi

**领域证明**：`ThirdPartyAnalysis/Pi.lean`  
**适配层**：`Harness/Adapters/Pi.lean`  
**接入组件**：`Lens`

### Lens

```lean
def branchLens : Harness.Lens Pi.Session (List Pi.Entry)
```

- `get s = s.active`
- `put s b = { s with active := b }`
- lens 律由 `rfl`。

框架检查：

- `PiFramework.branch_get_put`
- `PiFramework.branch_put_get`
- `PiFramework.switch_preserves_store`：写回视图不改变 store。

Pi 的关键约束不是 lens 律，而是 **store 不可变**；因此适配层额外证明 `put` 只改
`active`，`store` 保持。领域定理 `Pi.compact_preserves_store`、`Pi.compaction_batch_whole`
仍在 `ThirdPartyAnalysis/`。

### 领域定理（保留在 ThirdPartyAnalysis）

- `Pi.chain_append`：追加保持分支链。
- `Pi.compaction_kept_eq`：压缩投影 = 摘要 + `drop firstKept`。
- `Pi.compaction_batch_whole`：压缩不拆工具批次。
- `Pi.follow_requires_idle`、`Pi.steering_takes_priority`、`Pi.next_total_le`：队列顺序。
- `Pi.apply_diff`：系统提示词 section 的 diff/apply 精确复原。

---

## 3. DeepSeek Harness

**领域证明**：`ThirdPartyAnalysis/Dsh.lean`  
**适配层**：`Harness/Adapters/Dsh.lean`  
**接入组件**：`LogAlgebra`、`RegistryAlgebra`

### LogAlgebra

```lean
def logAlgebra : Harness.LogAlgebra DSH.Event DSH.Msg
```

字段：

- `toMsg := DSH.toMsg`
- `derive := DSH.derive`
- `derive_nil` 由 `rfl`
- `derive_none` / `derive_some` 由 `DSH.derive` 的定义化简。

框架定理直接给出：

- `DshFramework.append_via_framework` ← `Harness.LogAlgebra.derive_append`
- `DshFramework.witness_via_framework` ← `Harness.LogAlgebra.derive_witness`
- `DshFramework.projected_via_framework` ← `Harness.LogAlgebra.derive_projected`

### RegistryAlgebra

```lean
def registryAlgebra : Harness.RegistryAlgebra DSH.Reg
```

字段来自 DSH 已有定理：

- `mount := DSH.mount`
- `unmount := DSH.unmount`
- `mount_append := DSH.mount_append`
- `unmount_append := DSH.unmount_append`
- `unmount_clean := DSH.unmount_of_clean`
- `lifo := DSH.lifo_dispose`

框架定理：

- `DshFramework.lifo_via_framework` ← `registryAlgebra.lifo`

### 领域定理（保留在 ThirdPartyAnalysis）

- `DSH.unmount_mount_self`：挂载自己的注册后立即卸载回到原状。
- `DSH.unmount_comm`：不同 owner 的卸载交换。
- `DSH.visible_other_register` / `own_registration_gone_after_dispose`：scope 隔离。
- `DSH.derive_projected`：压缩只丢前缀、摘要必须被记录。
- `DSH.closeTurn_none`：有欠账时 turn 不能关闭。

---

## 4. OpenAI Codex

**领域证明**：`ThirdPartyAnalysis/Codex.lean`  
**适配层**：`Harness/Adapters/Codex.lean`  
**接入组件**：`GateAlgebra`

### Safety → Gate

```lean
def safetyToCheck : Codex.Safety → Harness.Check
```

- `autoApprove → allow`
- `askUser → ask`
- `reject → deny`

`gateAlgebra` 用 `Codex.Safety` 作为 `C`、`Harness.BrokerDecision Codex.Command` 作为 `B`、
`Codex.Command`（`List String`，模型提交的命令 token 序列）作为 `I`：

- `deny := .reject ""`
- `ask := .askUser`
- `run := runSafety`，内部调用 `Harness.gateRun`。

框架检查：

- `CodexFramework.reject_maps_deny`
- `CodexFramework.ask_maps_ask`
- `CodexFramework.auto_maps_allow`
- `CodexFramework.gateAlgebra` 的五个字段
- `CodexFramework.assessPatch_empty_maps_deny`
- `CodexFramework.assessPatch_unless_trusted_maps_ask`
- `CodexFramework.assessPatch_never_unconstrained_maps_deny`
- `CodexFramework.assessPatch_constrained_sandboxed_maps_allow`
- `CodexFramework.guard_forbidden_maps_deny` / `guard_forbidden_no_exec`
- `CodexFramework.deny_wins_maps` ← `Codex.compound_forbidden`

Codex 的补丁安全是 `assessPatch`；适配层证明它的拒绝/询问/自动批准分别映射到 gate 的
`deny`/`ask`/`allow`，从而框架定律适用。领域侧 `Codex.guard` 把 execpolicy、approval
与 sandbox 组合成单一 `Safety`，其 forbidden 分支经适配层映射后永不执行。

### 领域定理（保留在 ThirdPartyAnalysis）

- `Codex.eval_forbidden` / `compound_forbidden`：deny-wins。
- `Codex.eval_all_allow`：全部 allow 才 allow。
- `Codex.promptAllowed` 系列：Never/OnRequest/Granular。
- `Codex.dangerous_not_never_prompts`：危险命令至少 prompt。
- `Codex.read_only_denies_write` / `workspace_write_requires_root`：sandbox。
- `Codex.assessPatch` 系列：空补丁、UnlessTrusted、Never、Granular。
- `Codex.guard_forbidden_never_executes` / `guard_sandbox_write_never_executes`：
  组合 guard 下 forbidden 与 sandbox 拒绝写都不执行。
- `Codex.policyDecision_unmatched` / `guard_never_unmatched_allows`：
  未命中规则时消费 `unmatchedDecision`。
- `Codex.assemble_total_le`：AGENTS.md 预算。

---

## 5. ZCode

**领域证明**：`ThirdPartyAnalysis/ZCode.lean`  
**适配层**：`Harness/Adapters/ZCode.lean`  
**接入组件**：`GateAlgebra`、`PlanAlgebra`

### GateAlgebra

ZCode 的 `Check`/`BrokerDecision`/`Execution` 与框架不同类型，因此适配层做映射：

```lean
def toHarnessExec (e : ZCode.Execution) : Harness.Execution ZCode.Invocation
def run (c) (b) (i) := toHarnessExec (ZCode.runTool c b i)
```

`gateAlgebra` 用 `run` 作为 `run`，五个字段来自 ZCode 已有定理：

- `deny_no_exec := ZCode.sync_deny_never_executes`
- `ask_none_no_exec := ZCode.ask_without_broker_fails_closed`
- `broker_deny_no_exec := ZCode.broker_deny_does_not_execute`
- `modify_executes := ZCode.broker_modify_executes`
- `modify_input := ZCode.broker_modify_replaces_input`

### PlanAlgebra

```lean
def planAlgebra : Harness.PlanAlgebra ZCode.Mode ZCode.ToolClass
```

- `allows := ZCode.modeAllows`
- `plan := .plan`
- `plan_subset := ZCode.plan_not_wider`

框架定理：

- `ZCodeFramework.plan_subset_instance` ← `planAlgebra.plan_subset`

### 领域定理（保留在 ThirdPartyAnalysis）

- `ZCode.deny_if_any` / `ask_if_any` / `allow_requires_all`：per-invocation 求值。
- `ZCode.compound_partial_still_asks`：部分覆盖仍 ask。
- `ZCode.compound_all_covered_allows`：全部覆盖才 allow。
- `ZCode.unsafe_prefix_never_covers` / `unsafe_exact_covers`：AST fallback。
- `ZCode.ask_without_broker_fails_closed`：fail closed。
- `ZCode.broker_modify_replaces_input`：modify 是完整替换。
- `ZCode.plan_not_wider`：plan 只收紧。

---

## 6. goose

**领域证明**：`ThirdPartyAnalysis/Goose.lean`  
**适配层**：`Harness/Adapters/Goose.lean`  
**接入组件**：`GateAlgebra`

对应 [aaif-goose/goose](https://github.com/aaif-goose/goose)（v1.62.0）。goose 分成
oi-kit 状态机与 goose agent 两层：operation 决定下一步，permission inspector 决定
工具调用是 allow / deny / ask，approval operation 在用户确认前 yield。

### 状态机

- `firstApplicable_nil` / `firstApplicable_all_notApplicable`：所有 operation 都不适用时 yield；
- `firstApplicable_applied` / `firstApplicable_yielded` / `firstApplicable_yieldedWith`：
  第一个适用的 operation 决定本次 pass 的结果；
- `runPass_applied`：`applied` 先应用 effects 再继续；
- `runPass_yielded` / `runPass_yieldedWith`：yield 停止，`yieldedWith` 先保存 effects；
- `applyEffects_append`：effects 按列表顺序应用。

### Permission 模式

- `lookup_never` / `lookup_always` / `lookup_ask` / `lookup_none`：用户 permission
  的 Never > Always > Ask 优先级；
- `inspect_auto`：Auto 模式全部 allow；
- `inspect_approve_unknown`：Approve 模式对未知工具要求确认；
- `inspect_smart_readonly`：SmartApprove 对只读注解工具 allow；
- `inspect_smart_manage_extensions`：扩展管理工具强制确认；
- `inspect_never_denies`：非 Auto 模式下显式 NeverAllow 总是 deny；
- `inspect_smart_unknown`：SmartApprove 的未知工具交给只读检测，检测为否则确认。

### Approval 与持久化

- `approval_allow_executable` / `approval_deny_not_executable` /
  `approval_ask_not_executable`：只有 allow 才把请求标记为可执行；
- `approval_ask_waits`：ask 进入等待集合；
- `deny_answer_error` / `allow_answer_seen`：确认回答的放行/拒绝分支；
- `confirm_always_allow` / `confirm_always_deny`：AlwaysAllow/AlwaysDeny 写回 store；
- `confirm_once_unchanged`：AllowOnce/DenyOnce/Cancel 不持久化。

### Extension 与子 agent

- `extension_no_allowlist_all_tools`：未设置 allowlist 时允许 extension 的全部 tools；
- `extension_not_in_allowlist_denied` / `extension_not_in_tools_denied`：越界工具被拒绝；
- `extension_not_allowed_no_call`：不允许的调用不会执行；
- `subagent_cannot_delegate`：subagent 不能再派生 subagent；
- `foreign_subagent_rejected` / `own_subagent_accepted`：父 session 只启动
  `parent_session_id` 匹配的 subagent。

### GateAlgebra

```lean
def actionToCheck : Goose.Action → Harness.Check
def runTool (a) (broker) (input) := Harness.gateRun (actionToCheck a) broker input
def gateAlgebra : Harness.GateAlgebra Goose.Action (BrokerDecision String) String
```

框架定理：

- `GooseFramework.inspect_deny_no_exec`：inspector deny ⇒ 不执行；
- `GooseFramework.inspect_ask_no_broker_no_exec`：ask + 无 broker ⇒ fail closed；
- `GooseFramework.user_never_no_exec`：非 Auto 的显式 NeverAllow ⇒ 不执行；
- `GooseFramework.gateAlgebra` 的五个字段。

### 统一 `System` / `WorkflowSystem`

goose session 还装配成完整的统一实例：

```lean
def gooseSystem : System GooseRunState GooseRunState GooseCmd Unit
def gooseWorkflowSystem :
    WorkflowSystem Goose.Mode GooseRunState GooseRunState GooseCmd Unit
```

- `gooseSystem`：`request → inspect → execute/discard`，`approval` 未确认时 policy 停住；
- `gooseWorkflowSystem`：`definition = mode`，`waiting = isWaiting`，
  `resume` 只接受 `confirm`；
- `step_mode` / `resume_mode` / `goose_runWith_definition`：整条外部命令序列保持 mode 不变；
- `step_guard`：`System.step` 成功蕴含 guard。

### 边界

不形式化 Rust async runtime、MCP 传输、session 文件格式、LLM 只读检测的模型质量、
真实 sandbox/syscall、ACP/UI 协议。

---

## 7. Harness²

**领域证明**：`ThirdPartyAnalysis/Harness2.lean`  
**适配层**：`Harness/Adapters/Harness2.lean`  
**接入组件**：`GateAlgebra`

对应 [google-research/harness2](https://github.com/google-research/harness2)（v0.1.0）。
Harness² 是 **递归 harness 优化**：固定模型权重，围绕模型的 c1..c8 harness 被
Propose–Probe–Compose 反复编辑；task-level 递归与 harnessing-level 递归共享同一套预算。

### 预算恒等式

- `expectedRollouts` / `expectedSessions`：`R = 4k`、`P = 3k`；
- `parallelStages_length` / `sequentialStages_length`：两种模式都是 3k stages；
- `rolloutLabels_length`：base k + 3k = 4k rollouts；
- `schedule_counts`：两种模式的标签数量都满足预算恒等式；
- `wf_counts` / `wf_nodup`：Ledger 的 R/P 与无重复标签。

### editable surface 与 proposal

- `read_mem` / `offsurface_not_read` / `reserved_not_read`：只能读 editable surface，
  越界路径和保留脚本不会进入 proposal 输入；
- `tryProposal_valid`：只有 `valid = true` 的 proposal 才会被接受；
- `improveStage_accepted`：接受的结果来自第一次或第二次合法 proposal；
- `improveStage_fellBack`：两次都不合法时，结果等于 fallback。

### selection pool

- `poolLabels_length`：parallel 的 pool 是 `agg1..aggk`，sequential 是 `c1..ck`，长度 k；
- `base_not_in_pool` / `base_not_chosen`：base/reference execution 不在 pool 中；
- `chosen_mem_pool`：selection 只能从 pool 里取。

### library 与 judge

- `add_same_domain_valid`：同 domain 且 cue/lesson/evidence 都非空才入库；
- `add_other_domain_none` / `add_invalid_none`：跨 domain 或证据不完整不入库；
- `judge_selection_failed`：selection 失败时 judge 返回 `none`；
- `judge_failed_not_zero`：judge 失败不是 0；
- `ungraded_frac_none`：没有分子/正分母时 fraction 为 `none`，不进入分母。

### GateAlgebra

```lean
def validityToAcceptance : Bool → Acceptance
def runAcceptance (valid) (broker) (input) :=
  Harness.gateRun (acceptanceToCheck (validityToAcceptance valid)) broker input
def gateAlgebra : Harness.GateAlgebra Acceptance (BrokerDecision String) String
```

框架定理：

- `Harness2Framework.invalid_not_accepted`：validation 失败 ⇒ 不接受；
- `Harness2Framework.valid_accepted`：validation 成功 ⇒ 接受；
- `Harness2Framework.gateAlgebra` 的五个字段。

### 统一 `System` / `WorkflowSystem`

Harness² 的递归控制循环也装配成统一实例：

```lean
def harness2System : System Harness2RunState Harness2RunState Harness2Cmd Unit
def harness2WorkflowSystem :
    WorkflowSystem (Harness2.Mode × Nat) Harness2RunState Harness2RunState
      Harness2Cmd Unit
```

- `harness2System`：按 3k stages 推进 propose/advance，然后 select、judge；`halt` 看 judged；
- `harness2WorkflowSystem`：`definition = (mode, k)`，`waiting` 是 selection 已提交但未 judge；
- `step_plan` / `resume_plan` / `harness2_runWith_plan`：整条外部命令序列保持 `(mode, k)`；
- `resume_waiting` / `step_guard`：外部 judge 只在 waiting 时发生，step 成功蕴含 guard。

### 边界

不形式化 Python/uv 运行时、OpenCode/Codex executor、benchmark adapter、真实 LLM
proposal 质量、judge 模型、Docker/Pandoc 等外部工具。

---

## 8. 框架组件 ↔ 实例总表

| 框架组件 | FreeHand | Pi | DSH | Codex | ZCode | goose | Harness² |
|---|---|---|---|---|---|---|---|
| `Lens` | ✅ `contextLens` | ✅ `branchLens` | — | — | — | — | — |
| `Machine` | 回路抽象 | 回路抽象 | 回路抽象 | 回路抽象 | 回路抽象 | 回路抽象 | 回路抽象 |
| `MonotoneStep` | ✅ `monotone` | — | — | — | — | — | — |
| `LogAlgebra` | — | — | ✅ `logAlgebra` | — | — | — | — |
| `RegistryAlgebra` | — | — | ✅ `registryAlgebra` | — | — | — | — |
| `GateAlgebra` | — | — | — | ✅ `gateAlgebra` | ✅ `gateAlgebra` | ✅ `gateAlgebra` | ✅ `gateAlgebra` |
| `PlanAlgebra` | — | — | — | — | ✅ `planAlgebra` | — | — |

「回路抽象」表示该 harness 的 loop 可以用 `Machine` 描述，但适配层没有为它单独建一个
record；它的领域 loop 证明仍在 `ThirdPartyAnalysis/`。

---

## 9. 复现

```bash
lake build
```

然后可以单独检查：

```lean
#check FreeHandFramework.fuel_turn_bound
#check PiFramework.branch_get_put
#check DshFramework.witness_via_framework
#check CodexFramework.gateAlgebra
#check ZCodeFramework.plan_subset_instance
```

所有适配层定理均无 `sorry`；领域证明保留原有结构。
EOF