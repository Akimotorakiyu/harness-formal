# 统一视角下的评价：七个单 agent/meta harness 与六个编排

## 0. 评价范围

这不是产品评测，也不是性能比较。评价尺子来自本仓库已经形式化的统一模型：

```text
System (S C Cmd Cap)
  view   : S → C
  policy : C → Cmd
  current: S → Option Cap
  guard  : S → Cap → Cmd → Prop
  step   : S → Cap → Cmd → Option (S × Cap)
  commit : S → Cmd → S
  halt   : S → Cmd → Bool
```

编排在此基础上增加 `spawn` / `join` / `cancel`：

> 控制面选转移；delegation 生成带衰减 `Cap`、投影上下文的子状态机。

因此只评价结构不变量：

- `Cap` 是否显式、线性、与完成权威一致；
- `guard` 放在哪一层、粒度多细；
- `view/adopt` 的上下文所有权；
- `commit` 是否留下可审计证据；
- `halt` 的终止条件；
- `spawn` 的粒度和递归层级。

不评价 UI、数据库、网络协议、提示词质量和真实实现正确性。

---

## 1. 七个单 agent/meta harness：都是 `Cap` 隐式的 `System`

| 系统 | `Cap` | 控制面重心 | 上下文所有权 | 终止条件 | 评价 |
|---|---|---|---|---|---|
| **FreeHand** | 隐式 turn token | 几乎无 guard，模型自管 | 模型可改 transcript | 无工具调用 / 预算 | 自主性最高，guard 与审计最弱 |
| **Pi** | 隐式 run token | harness 管投影 | append-only session tree | 队列空 / 无工具 | 历史不可变，`get` 的树投影最复杂 |
| **DSH** | 隐式 run token | 工具/事件管线 | append-only event log | 无欠账 | 审计与插件可逆性强，`Cap` 仍隐式 |
| **Codex** | approval ticket / sandbox policy | execpolicy × sandbox × approval | rollout + config | 请求完成 | 安全边界强，但决策单位偏整条命令 |
| **ZCode** | broker ticket | AST + per-invocation + plan | session + rules | 请求完成 | 权限粒度最细，guard 复杂度最高 |
| **goose** | 隐式 run token / approval ticket | permission inspector + approval | session + conversation | pass yield / 无 operation 适用 | 状态机显式，permission 模式分层清楚 |
| **Harness²** | 隐式 run token / recursion budget | proposal validation + selection | executable runs + harness tree | k 轮 recursion 完成 | 递归优化 harness，selection/judge 分离 |

用统一视角看，它们不是七套回路，而是同一个回路把复杂度放在了不同函数上：

- **FreeHand** 放在 `adopt`：模型可以重写状态，所以最自由。
- **Pi** 放在 `get`：`adopt` 基本恒等，历史不可变。
- **DSH** 放在 `commit/derive`：事件日志是唯一事实源。
- **Codex** 放在 `guard`：先决定命令能不能跑。
- **ZCode** 把 `guard` 细分到每个 invocation，`ask` 还能进 broker 修改输入。
- **goose** 把 `guard` 放在 permission inspector，`approval` operation 在确认前 yield。
- **Harness²** 把复杂度放在 proposal validation 与 harness 编辑，judge 在 selection 之后。

它们（包括 goose 的 foreground subagent 与 Harness² 的 harness 优化）都没有把多 agent 作为执行层原语；
子 agent 是 session 层的受控派生，不是 loop 的原语。

---

## 2. 六个编排：`Cap` 显式，`Cmd` 变成控制命令

| 系统 | `Cap` 形态 | 控制面 | 完成权威 | 取消/回收 | 评价 |
|---|---|---|---|---|---|
| **Orca** | `dispatchId` | coordinator / Run | active dispatch | dispatch / stop | dispatch 生命周期干净，gate 明确 |
| **Multica** | `assignee + runId` | issue board + squad | assignee run | run cancellation | 最像人类任务板，fencing 相对轻 |
| **Paperclip** | `epoch + token` | org chart + heartbeat | lease token + assignee | lease 到期 requeue / poison | 所有权/fencing 最强，组织开销也最大 |
| **T3 Code** | `parent thread + run` | thread tree | provider turn | parent stop cascade | 最贴合 coding agent，权限继承清晰 |
| **DeerFlow** | `capacity slot + delegation identity` / `execution epoch + decision` | lead 工具调用 + Gateway task tree | 当前 decision 的全部子任务成功 | 取消推进 epoch | 唯一显式两层：Run 内 spawn + 持久 task 树 |
| **LoopForge** | `run generation + attempt` | LOOP DAG + human gate | 当前 generation 与 attempt | 取消分支 / 重跑恢复 | 交付流程最完整：路由、汇合、人工签收、可重跑 |

关键差异：

- **Orca** 的 `Cap` 是“一次 dispatch”。控制面核心是 dispatch 的创建/完成/过期。
- **Multica** 的 `Cap` 是“issue 的 assignee/run”。控制面最接近任务板。
- **Paperclip** 的 `Cap` 是“租约”。组织、心跳、epoch/token 都进入所有权判定。
- **T3 Code** 的 `Cap` 是“父 thread 的 run”。delegation 是线程树上的子 run，权限只能收窄。
- **DeerFlow** 的 `Cap` 有**两层**：
  - lead 的 `task`：容量槽 + delegation 身份；
  - Gateway 的 coordination task：execution epoch + current decision。
- **LoopForge** 的 `Cap` 是“run generation + 节点 attempt”。`bumpGeneration` 推进
  run generation；失败结果还必须匹配当前 attempt，旧执行不能覆盖重跑。该视角已在
  `ThirdPartyAnalysis/Orchestration/LoopForgeSystem.lean` 中装配成 `loopForgeSystem`，
  并用 `loopForgeWorkflowSystem` 接入 frozen workflow 与 human gate。

所以 DeerFlow 是唯一明确出现**两层 `System` 组合**的：

```text
Control layer A: lead System
  Cmd = task / batch_task
  Cap = capacity slot + call identity

Control layer B: coordination System
  Cmd = plan / claim / settle / cancel
  Cap = execution epoch + accepted decision
```

---

## 3. 控制面与 delegation 的同一张表

| 维度 | 单 agent | Orca | Multica | Paperclip | T3 Code | DeerFlow | LoopForge |
|---|---|---|---|---|---|---|---|
| 控制面位置 | 模型循环内 | Run/Dispatch | issue board | 公司组织 | thread tree | lead + Gateway 两层 | LOOP 引擎 + 人工门禁 |
| 准入 | guard 很轻 | gate | `blocked_by` / autopilot | lease / approval | permission | capacity / quota / deps | join rule / gate / runner lease |
| 能力衰减 | 弱 | dispatch 派生 | assignee/squad | epoch/token | permission subset | Cap 槽位 + epoch | generation + attempt |
| 上下文 | transcript/session/log | Run mailbox | execution log | issue events | event journal | child scoped context + coordination ledger | run events / node artifacts |
| 终止 | 工具/预算 | active dispatch | assignee run | lease 结算 | provider turn | 全子任务成功 / epoch | 汇合完成 / 人工决定 |
| 主要代价 | 模型自治 | dispatch 时序 | 板级状态 | 组织与租约 | 线程/权限 | 两层账本一致性 | 图与门禁配置成本 |

---

## 4. 评价结论

1. **单 agent 的优劣，主要看复杂度放在哪个函数上。**
   FreeHand 放 `adopt`，Pi 放 `get`，DSH 放 `commit`，Codex 放 `guard`，
ZCode 放细粒度 `guard`，goose 放 permission inspector + approval yield。
   没有哪个更“正确”，只是把不变量放在了不同位置。

2. **编排的优劣，主要看 `Cap` 是否与完成权威一致。**
   Orca 用 dispatch，Multica 用 assignee/run，Paperclip 用 epoch+token，T3 用 thread/run，
   DeerFlow 用 decision+epoch，LoopForge 用 generation+attempt。只要完成时校验的 `Cap`
   与开始时铸造的 `Cap` 一致，系统就是可归属的。

3. **DeerFlow 的特殊性不是更强，而是分层更明确。**
   它把“同一 Run 内 spawn 子 agent”和“跨 Run 的持久 task 编排”分开。
   代价是两套账本、两套准入、两套终止语义；收益是容量、配额、依赖、decision
   都能在正确的层判定。

4. **证明的是结构不变量，不是产品优劣。**
   已证：guard 失败不执行、`Cap` 不复制、完成匹配 epoch、依赖未满足不 ready、
   取消 fence 旧执行。未证：提示词质量、模型策略好坏、真实实现正确性。

---

## 5. 选型启发

按统一视角，选型可以先问“控制面应该在哪”：

- 想让模型自己决定上下文和策略：**FreeHand**。
- 想历史不可变、可审计：**Pi / DSH**。
- 想强安全边界、命令级裁决：**Codex / ZCode**。
- 想人类任务板、issue/squad 路由：**Multica**。
- 想让 agent 自己当协调者、按 dispatch 推进：**Orca**。
- 想要租约、组织、心跳、强 fencing：**Paperclip**。
- 想以 coding thread / provider turn 为中心：**T3 Code**。
- 想显式区分“Run 内 spawn”和“持久 task tree”，并把容量/配额放进准入：
  **DeerFlow**。
- 想把固定交付阶段、条件路由、人工签收和从任意节点重跑放进同一个 LOOP：
  **LoopForge**。

一句话：

> **单 agent 是“一个 `Cap` 隐式、`Cmd` 为工具调用的 System”；
> 编排是“一个 `Cap` 显式、`Cmd` 为控制命令的 System”；
> DeerFlow 把这两层叠成了一个递归 System。**
