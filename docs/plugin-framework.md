# 统一插件框架：可逆、补偿与不可逆残差

## 0. 为什么需要比“注册表可逆”更宽

DSH/Cordis 的注册代数证明了一个很强的局部性质：

```text
mount(new, s) = s ++ new
unmount(owner, mount(new, s)) = s
```

但它只覆盖 **exact reversible registration**。真实插件还会产生：

- 文件写入、网络请求、外部 API 调用；
- 定时器、连接、子进程；
- 只能“补偿”、不能真正恢复的副作用；
- 完全不可逆、只能留下残差的动作。

如果统一框架假装这些都能被 `unmount` 撤销，性质就是假的。

`Harness/Plugin.lean` 的立场是：**把不可逆性显式建模，而不是藏在 cleanup 里。**

## 1. 三种恢复强度

| 模式 | 逆 | 保证 | 结果 |
|---|---|---|---|
| `pure` | 无 | 状态不变 | `restored` |
| `exact` | 存在 `g`，且 `g ∘ f = id` | 精确回到前态 | `restored` |
| `compensating` | 存在 `g`，只到 observational equivalence | 观察等价，不保证物理相等 | `compensated` |
| `irreversible` | 不存在 | 只能记录残差 | `irreversible` |

`UnloadOutcome` 明确区分：

```lean
inductive UnloadOutcome (S) where
  | restored (s : S)
  | compensated (s : S) (residual : String)
  | irreversible (s : S) (residual : String)
  | missing
```

这样“卸载干净”只在 `restored` 分支成立；不可逆 effect 永远不会冒充精确逆。

## 2. Effect 与 Ledger

```lean
structure Effect (S) where
  kind    : EffectKind
  forward : S → S
  undo    : Option (S → S)
  residual: String
  owner   : Nat
```

三条核心性质：

- `Effect.Exact`：存在 `g`，`g (e.apply s) = s`；
- `Effect.Compensates Obs`：存在 `g`，`Obs (g (e.apply s)) s`；
- `Effect.Irreversible`：`kind = irreversible ∧ undo = none`。

Ledger 按 LIFO 回滚：

```text
apply  = foldl forward
revert = foldl (bind undo) over reverse
```

关键定理：

- `Ledger.revert_exact`：全 exact 链，`revert (apply s) = some s`；
- `Ledger.revert_irreversible_singleton`：不可逆链，`revert s = none`；
- `exact_unload_restored`：精确 effect 卸载为 `restored`；
- `irreversible_unload_never_restored`：不可逆 effect 只返回 `irreversible`；
- `compensating_unload_compensated`：补偿 effect 只返回 `compensated`。

## 3. Plugin 与 Engine

```lean
structure Plugin (S) where
  name     : String
  owner    : Nat
  requires : List String
  provides : List String
  effects  : List (Effect S)

structure Engine (S) where
  state    : S
  ledger   : Ledger S
  active   : List String
  provided : List String
```

- `Plugin.apply` / `Plugin.revert` 走自己的 effect 链；
- `Plugin.unload` 先检查 `hasIrreversible`，有则返回残差；
- `Engine.load` 追加 effect 账本、active 名称和 provided 能力；
- `Engine.exact_load_unload`：精确插件在 engine 上回到旧 state；
- `Engine.load_preserves_requires`：加载不会破坏已有依赖满足性；
- `Engine.load_provides`：加载后，插件的 provides 出现在 provided 中。


## 3.5 生命周期

插件不只是 effect 链，还有生命周期。`PluginRuntime` 把状态显式化：

```text
registered -> starting -> active -> stopping -> disposed
                       \-> failed
active -> reloading -> starting -> active
```

```lean
inductive PluginStatus
  | registered | starting | active | reloading | stopping | disposed | failed

inductive PluginEvent
  | start | activate | reload | stop | dispose | fail
```

`PluginRuntime.step` 对非法转移返回 `none`，不会静默前进。

关键定理：

- `step_start_requires_registered_or_reloading`：只有 registered/reloading 能 start；
- `step_activate_requires_starting`：只有 starting 能 activate；
- `step_reload_requires_active`：只有 active 能 reload；
- `reload_enters_reloading`：reload 先进入 reloading，再重新 start；
- `disposed_cannot_activate` / `failed_cannot_activate`：终态不能直接复活；
- `active_cannot_start`：active 不能重复 start；
- `stop_enters_stopping`：active/starting/reloading 只能进入 stopping。

## 3.6 事件 handler

Pi 的 extension 不是只注册工具，还会拦截事件。框架把 handler 抽象为：

```lean
inductive HandlerOutcome (P)
  | proceed
  | block
  | modify (payload : P)

structure Handler (E P) where
  order : Nat
  run : E → P → HandlerOutcome P
```

`Handler.chain` 按列表顺序执行：

- `proceed`：继续下一个 handler；
- `block`：短路，后续不执行；
- `modify p'`：把新 payload 交给后续。

定理：

- `chain_nil`：空链返回 `proceed`；
- `chain_block_head`：队首 block 直接短路；
- `chain_modify_head`：队首 modify 后，后续看到新 payload；
- `chain_continue_head`：队首 proceed 后，后续从原 payload 继续。

`LifecycleHooks` 把 start/stop/reload 各表示成一条 handler 链；`start_hook_block_short_circuits`
说明 start hook 的 block 会短路。


## 3.7 嵌套插件

插件可以嵌套。`NestedPlugin` 用树表示：

```lean
inductive NestedPlugin (S)
  | leaf (p : Plugin S)
  | node (p : Plugin S) (child : NestedPlugin S)
  | fork (left right : NestedPlugin S)
```

展平顺序：

```text
flatten(leaf p)      = [p]
flatten(node p c)    = p :: flatten c
flatten(fork l r)    = flatten l ++ flatten r
```

effect 链是展平后按顺序拼接：

```lean
effects(t) = t.flatten.flatMap (fun p => p.effects)
```

关键定理：

- `NestedPlugin.effects_exact`：如果展平后的每个插件都是 exact，则嵌套树的所有 effect 都是 exact；
- `NestedPlugin.revert_exact`：嵌套树的 `revert (apply s) = some s`；
- `NestedPlugin.exact_unload`：嵌套树卸载返回 `restored`；
- `NestedPlugin.irreversible_not_restored`：嵌套树含不可逆 effect 时只返回 `irreversible`；
- `NestedPlugin.hasIrreversible_eq_false`：全 exact 的嵌套树没有不可逆 effect。

生命周期顺序：

```lean
RuntimeTree.node r l r'
```

`RuntimeTree.dispose` 只有在左右子树都 `allDisposed` 时才允许父 dispose：

- `dispose_blocked_by_active_left`：左子树还活着，父 dispose 返回 `none`；
- `dispose_blocked_by_active_right`：右子树还活着，父 dispose 返回 `none`。

这保证嵌套插件的卸载顺序是**子先父后**，而不是父先消失、子变孤儿。


## 3.8 生命周期顺序与 reactive 激活

`RuntimeTree` 现在还给出显式顺序：

```lean
def startOrder : RuntimeTree S → List String
  | leaf r => [r.plugin.name]
  | node r l r' => r.plugin.name :: (l.startOrder ++ r'.startOrder)

def stopOrder : RuntimeTree S → List String
  | leaf r => [r.plugin.name]
  | node r l r' => r'.stopOrder ++ l.stopOrder ++ [r.plugin.name]
```

即：

- 启动：父 → 左 → 右；
- 停止：右 → 左 → 父（启动顺序的严格逆）。

定理：

- `startOrder_node`：父在启动序列最前；
- `stopOrder_node`：父在停止序列最后；
- `stopOrder_eq_reverse_startOrder`：停止顺序等于启动顺序的逆；
- `startTrace_node`：实际事件序列是父 start/activate → 左 → 右；
- `stopTrace_node`：实际停止事件是右 → 左 → 父 stop/dispose。

reactive 激活：

```lean
def satisfies (required provided : List String) : Bool

def Engine.activate (e) (p) : Option (Engine S) :=
  if satisfies p.requires e.provided then some (e.load p) else none
```

已证：

- `satisfies_true_iff`：Bool 版本等价于 `Satisfies`；
- `activate_some_requires`：激活成功 ⇒ 依赖满足。

## 4. 空间维度：requires / provides

`Satisfies required provided := ∀ r ∈ required, r ∈ provided`。

这对应论文的 reactive coeffect：

- 插件只有在 `requires ⊆ provided` 时才应激活；
- 加载新插件不能破坏已有依赖；
- 卸载 provider 需要触发依赖者的 deactivation（本文件只证明静态满足性，完整 reactive 生命周期在工程层实现）。

## 5. 与 DSH 的关系

DSH 的注册代数可以看作本框架的一个片段：

```text
DSH registry effect  =  Effect.kind = .exact
DSH unmount(owner)   =  owner-scoped revert
```

本框架把不可逆 effect 从“假装可逆”里拆出来：

```text
exact        -> restored
compensating -> compensated + residual
irreversible -> irreversible + residual
```

这不是削弱 DSH，而是把它放回一个更诚实的位置：**注册表 effect 可逆；外部副作用不一定。**

## 6. 边界

- 不形式化真实文件/网络/数据库事务；
- 不保证任意外部副作用都能补偿；
- 不包含完整并发、取消竞态和异步 fiber；
- 不把 `owner` 的权限/隔离策略全部展开；
- `requires/provides` 只做静态满足性与加载单调性，未实现完整 reactive 重放。

形式化文件：`Harness/Plugin.lean`。
