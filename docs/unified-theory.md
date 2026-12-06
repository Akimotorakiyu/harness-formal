# 统一理论的语义层：trace、refinement、invariant、liveness

## 0. 为什么还需要这一层

`Harness/Unified.lean` 给出：

```lean
structure System (S C Cmd Cap) where
  view, policy, current, guard, step, commit, halt
```

但这只是**接口形状**。如果没有语义，几乎任何带 `Option` 的转移系统都能塞进来，统一就会变成“字段统一”。

`Harness/Calculus.lean` 补四件事：

1. **Trace 语义**：一次运行产生什么命令序列；
2. **Refinement**：实现何时细化规范；
3. **Invariant**：所有可达状态保持的性质；
4. **Liveness 骨架**：`Eventually` / `Always` / `LeadsTo`。

## 1. Trace

```lean
inductive Trace (m : System S C Cmd Cap) : S → List Cmd → S → Prop where
  | nil (s) : Trace m s [] s
  | step : m.tick s = some (s', c) → m.halt s' c = false →
           Trace m s' rest s'' → Trace m s (c :: rest) s''
  | halt : m.tick s = some (s', c) → m.halt s' c = true →
           Trace m s [c] s'
```

`Traces m s tr` 表示从 `s` 出发存在一条以 `tr` 为命令序列的 trace。

## 2. Refinement

```lean
def RefinesFrom (impl spec : System S C Cmd Cap) (s_impl s_spec : S) : Prop :=
  ∀ tr, Traces impl s_impl tr → Traces spec s_spec tr

def Refines (impl spec : System S C Cmd Cap) (s : S) : Prop :=
  RefinesFrom impl spec s s
```

即：实现允许的每条可观察命令序列，规范也允许。

已证：

- `refines_refl`
- `refines_trans`

这是行为层的细化，不是 `run` 相等；后者太强。

## 3. Bisimulation

```lean
def Bisim (m₁ m₂ : System S C Cmd Cap) (R : S → S → Prop) : Prop := ...
```

要求：

- 两边 tick 是否 stuck 一致；
- 左边每条 tick 都能被右边同命令匹配；
- 右边每条 tick 都能被左边同命令匹配；
- halt 结果一致；
- 后继状态满足 `R`。

已证：

- `Bisim.refl`
- `Bisim.trace_left`：左侧 trace 可被右侧逐步模拟；
- `bisim_refines_both`：bisimulation 给出双向 `RefinesFrom`。

所以 bisimulation 已经不只是定义，而是能推出 trace 包含。

## 4. Invariant

```lean
def Invariant (m : System S C Cmd Cap) (P : S → Prop) : Prop :=
  ∀ n s, P s → P (m.run n s)
```

如果单步保持：

```lean
def StepPreserves (m) (P) : Prop :=
  ∀ s s' c, m.tick s = some (s', c) → P s → P s'
```

则：

```lean
theorem invariant_of_step_preserves :
  StepPreserves m P → Invariant m P
```

证明按 fuel 归纳，`tick = none` 时状态不变，`halt = true` 时用单步保持，否则递归。

这条定理让业务状态机、插件生命周期、board 都能用同一个不变量模式，而不是每个模块重写。

## 5. Liveness 骨架

```lean
def Eventually (m) (s) (P) : Prop := ∃ n, P (m.run n s)
def Always (m) (s) (P) : Prop := ∀ n, P (m.run n s)
def LeadsTo (m) (s) (P Q) : Prop :=
  ∀ n, P (m.run n s) → ∃ k, Q (m.run (n + k) s)
```

已证：

- `Eventually.mono`
- `Always.mono`
- `LeadsTo.trans`

这些是最小骨架；公平性/对抗性 scheduler 下的活性仍需更强的 `Fair` 假设。

## 6. CapabilityOrder

```lean
structure CapabilityOrder (Cap) where
  le : Cap → Cap → Prop
  refl : ...
  trans : ...
```

已证 `le_refl`、`le_trans`。它是能力衰减的抽象偏序；具体系统可以实例化为：

- grant 子集；
- epoch/token 的单调；
- scope 的包含；
- capacity 槽位的从属关系。

## 7. 当前边界

- Trace 只记录命令，不记录完整事件/时间；
- Bisimulation 的定义已给出，但完整 trace 保持与传递性尚未补；
- `Eventually` 没有公平性假设，因此不能证明“最终一定发生”；
- 没有概率、实时、并发交错；
- 没有实现级 refinement（Rust/TS 到 Lean）。

## 8. 下一步

1. `Bisim.trans` / 组合下的 bisimulation 保持；
2. `Fair` + `LeadsTo` 的强/弱公平版本；
3. serial / parallel / supervise 组合算子；
4. capability lattice 与 noninterference；
5. 持久化日志的 replay refinement。
