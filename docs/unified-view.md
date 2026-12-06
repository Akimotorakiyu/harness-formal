# Agent 与编排的统一视角

## 0. 一句话

单 agent 与编排不是两层不同的东西，而是**同一个递归状态机的两种粒度**：

> 把 `spawn` 当成工具调用，编排就是单 agent；  
> 把 `step` 当成工作项，单 agent 就是编排的一个叶子。

---

## 1. 统一机器

把单 agent 的 `(S, C, A, get, adopt, π, δ, halt)` 扩展一个**线性凭证** `K`：

```lean
structure System (S Cmd Cap : Type) where
  view   : S → C
  policy : C → Cmd
  guard  : S → Cap → Cmd → Prop
  step   : S → Cap → Cmd → Option (S × Cap)
  commit : S → Cmd → S
  halt   : S → Cmd → Bool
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

## 4. 九个系统的 `Cap` 统一表

| 系统 | 单/编排 | `Cap` 形态 | `commit` |
|---|---|---|---|
| FreeHand | 单 | 隐式 turn token | transcript 写回 |
| Pi | 单 | 隐式 run token | session tree entry |
| DSH | 单 | 隐式 run token | event log |
| Codex | 单 | approval ticket / sandbox policy | rollout |
| ZCode | 单 | permission broker ticket | session event |
| Orca | 编排 | `dispatchId` | Run mailbox |
| Multica | 编排 | `assignee + runId` | execution log |
| Paperclip | 编排 | `claimEpoch + claimToken` | issue events |
| T3 Code | 编排 | `parent thread + run` | event-sourced journal |

统一之后，「完成必须可归属」对九个系统是同一句话：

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

这些性质已经在两个文件里分别证明：

- 单 agent：`Harness/Framework.lean` 的 `Machine.run_halted`、`Lens`、`GateAlgebra`。
- 编排：`Harness/Orchestration.lean` 的 `Task.complete`、`expire_poison`、
  `Gate`、`Grant`、`Journal`。

统一视角只是把它们放进同一个 `System` 签名；具体实例仍保留在
`ThirdPartyAnalysis/` 与 `ThirdPartyAnalysis/Orchestration/`。

---

## 6. 一句话总结

> **单 agent 是 `Cap` 隐式、`Cmd` 为工具调用的 `System`；  
> 编排是 `Cap` 显式、`Cmd` 为控制命令的 `System`。  
> 两者是同一个递归守卫状态机在不同粒度上的实例。**

性能、基准、产品形态仍然各说各好；但机制上，它们不是两套东西。

---

## 7. 边界

- 这是**结构统一**，不是行为等价：单 agent 的内部策略与编排的调度策略仍是各自实现。
- `System` 签名是概念层；Lean 中目前分别由 `Machine` 与 `Orchestration` 组件证明，
  没有把它们收束成单个 Lean structure。
- 没有形式化递归 `run` 的终止性（递归深度 / fuel）与跨层栈安全。
- 九个系统的产品形态、UI、持久化后端、网络协议不在此视角内。
