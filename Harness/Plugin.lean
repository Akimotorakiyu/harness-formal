import Harness.Unified

/-!
# 统一插件框架：精确逆、补偿与不可逆残差

DSH 的注册代数只覆盖“可逆注册”。真实插件还会产生：

- 可精确逆转的 effect；
- 只能补偿、只能做到 observational equivalence 的 effect；
- 完全不可逆、只能留下残差的 effect；
- 依赖其他插件提供的能力（coeffect）；
- owner / scope 的生命周期。

本文件把这些统一成 `Effect` + `Plugin` + `Engine`：

```text
Effect   = kind + forward + optional undo + residual + owner
Plugin   = owner + requires + provides + effects
Engine   = state + ledger + active + provided
```

关键立场：**框架不假装不可逆 effect 可逆**。`UnloadOutcome` 明确区分
`restored`、`compensated`、`irreversible`，所以“卸载干净”只在可证的分支里成立。
-/

namespace Harness.Plugin

inductive EffectKind where
  | pure
  | exact
  | compensating
  | irreversible
  deriving Repr, DecidableEq

/-- 一个 effect：前向变换、可选逆、残差说明、owner。 -/
structure Effect (S : Type) where
  kind : EffectKind := .pure
  forward : S → S := id
  undo : Option (S → S) := none
  residual : String := ""
  owner : Nat := 0

def Effect.apply (e : Effect S) (s : S) : S :=
  e.forward s

def Effect.revert (e : Effect S) (s : S) : Option S :=
  match e.kind with
  | .pure => some s
  | _ => e.undo.map (fun g => g s)

/-- 精确可逆：存在逆函数，且在 effect 应用后的状态上确实回到前态。 -/
def Effect.Exact (e : Effect S) : Prop :=
  e.kind = .exact ∧
    ∃ g, e.undo = some g ∧ ∀ s, g (e.apply s) = s

/-- 补偿：只要求观察等价，不要求物理状态相等。 -/
def Effect.Compensates (e : Effect S) (Obs : S → S → Prop) : Prop :=
  e.kind = .compensating ∧
    ∃ g, e.undo = some g ∧ ∀ s, Obs (g (e.apply s)) s

/-- 不可逆：没有逆函数。卸载时只能报告残差。 -/
def Effect.Irreversible (e : Effect S) : Prop :=
  e.kind = .irreversible ∧ e.undo = none

/-- effect 链表；逆按 LIFO 累积。 -/
structure Ledger (S : Type) where
  entries : List (Effect S) := []

def Ledger.apply (l : Ledger S) (s : S) : S :=
  l.entries.foldl (fun s e => e.apply s) s

def Ledger.revert (l : Ledger S) (s : S) : Option S :=
  l.entries.reverse.foldl
    (fun acc e => acc.bind (fun s' => e.revert s')) (some s)

theorem Ledger.apply_cons (e : Effect S) (es : List (Effect S)) (s : S) :
    Ledger.apply { entries := e :: es } s =
      Ledger.apply { entries := es } (e.apply s) := rfl

theorem Ledger.revert_cons (e : Effect S) (es : List (Effect S)) (s : S) :
    Ledger.revert { entries := e :: es } s =
      (Ledger.revert { entries := es } s).bind (fun s' => e.revert s') := by
  simp [Ledger.revert, List.reverse_cons, List.foldl_append]

theorem Ledger.revert_exact (l : Ledger S)
    (h : ∀ e ∈ l.entries, e.Exact) (s : S) :
    l.revert (l.apply s) = some s := by
  cases l with
  | mk entries =>
      induction entries generalizing s with
      | nil => simp [Ledger.revert, Ledger.apply]
      | cons e es ih =>
          have he : e.Exact := h e (by simp)
          have hes : ∀ x ∈ es, x.Exact := by
            intro x hx
            exact h x (by simp [hx])
          rw [Ledger.apply_cons, Ledger.revert_cons, ih (e.apply s) hes]
          rcases he with ⟨hk, g, hg, hspec⟩
          simp [Effect.revert, hk, hg, hspec]

/-- 含不可逆 effect 的链表，revert 返回 none。 -/
theorem Ledger.revert_irreversible_singleton (e : Effect S)
    (h : e.Irreversible) (s : S) :
    Ledger.revert { entries := [e] } s = none := by
  rcases h with ⟨hk, hnone⟩
  simp [Ledger.revert, Effect.revert, hk, hnone]

/-- 卸载结果的三种诚实分支。 -/
inductive UnloadOutcome (S : Type) where
  | restored (s : S)
  | compensated (s : S) (residual : String)
  | irreversible (s : S) (residual : String)
  | missing

def Effect.unload (e : Effect S) (s : S) : UnloadOutcome S :=
  match e.kind with
  | .pure => .restored s
  | .exact =>
      match e.revert s with
      | some s' => .restored s'
      | none => .missing
  | .compensating =>
      match e.revert s with
      | some s' => .compensated s' e.residual
      | none => .missing
  | .irreversible => .irreversible s e.residual

theorem exact_unload_restored (e : Effect S) (h : e.Exact) (s : S) :
    e.unload (e.apply s) = .restored s := by
  rcases h with ⟨hk, g, hg, hspec⟩
  simp [Effect.unload, hk, Effect.revert, hg, hspec]

/-- 不可逆 effect 永远不会被报告成 `restored`。 -/
theorem irreversible_unload_never_restored (e : Effect S) (h : e.Irreversible) (s : S) :
    ∃ r, e.unload s = .irreversible s r := by
  rcases h with ⟨hk, _⟩
  exact ⟨e.residual, by simp [Effect.unload, hk]⟩

/-- 补偿 effect 只承诺 `compensated`，不冒充 `restored`。 -/
theorem compensating_unload_compensated (e : Effect S) (g : S → S) (s : S)
    (hk : e.kind = .compensating) (hg : e.undo = some g) :
    e.unload (e.apply s) = .compensated (g (e.apply s)) e.residual := by
  simp [Effect.unload, hk, Effect.revert, hg]

/-- 含不可逆 effect 时，整条链只能报告残差。 -/
def effectsHaveIrreversible (es : List (Effect S)) : Bool :=
  es.any (fun e => decide (e.kind = .irreversible))

/-- 含补偿 effect 时，整条链的卸载结果必须标成 `compensated`。 -/
def effectsHaveCompensating (es : List (Effect S)) : Bool :=
  es.any (fun e => decide (e.kind = .compensating))

/-- 取第一条补偿 effect 的残差说明。 -/
def compensatingResidual (es : List (Effect S)) : String :=
  (es.find? (fun e => decide (e.kind = .compensating))).map (fun e => e.residual) |>.getD ""

/-- 按 effect 种类给出诚实的卸载结果：不可逆 > 补偿 > 精确/纯。 -/
def effectsUnload (es : List (Effect S)) (s : S) : UnloadOutcome S :=
  if effectsHaveIrreversible es then
    .irreversible s "effect list contains an irreversible effect"
  else
    match Ledger.revert { entries := es } s with
    | none => .missing
    | some s' =>
        if effectsHaveCompensating es then
          .compensated s' (compensatingResidual es)
        else
          .restored s'

/-- 一个插件：owner、依赖、提供、effect 链。 -/
structure Plugin (S : Type) where
  name : String
  owner : Nat
  requires : List String := []
  provides : List String := []
  effects : List (Effect S) := []

def Plugin.apply (p : Plugin S) (s : S) : S :=
  Ledger.apply { entries := p.effects } s

def Plugin.revert (p : Plugin S) (s : S) : Option S :=
  Ledger.revert { entries := p.effects } s

def Plugin.Exact (p : Plugin S) : Prop :=
  ∀ e ∈ p.effects, e.Exact

def Plugin.hasIrreversible (p : Plugin S) : Bool :=
  effectsHaveIrreversible p.effects

def Plugin.hasCompensating (p : Plugin S) : Bool :=
  effectsHaveCompensating p.effects

theorem Plugin.hasIrreversible_eq_false (p : Plugin S) (h : p.Exact) :
    p.hasIrreversible = false := by
  unfold Plugin.hasIrreversible effectsHaveIrreversible
  apply List.any_eq_false.mpr
  intro e he
  have hek := (h e he).1
  simp [hek]

theorem Plugin.hasCompensating_eq_false (p : Plugin S) (h : p.Exact) :
    p.hasCompensating = false := by
  unfold Plugin.hasCompensating effectsHaveCompensating
  apply List.any_eq_false.mpr
  intro e he
  have hek := (h e he).1
  simp [hek]

/-- 插件卸载结果：不可逆优先；否则补偿标成 `compensated`，精确/纯标成 `restored`。 -/
def Plugin.unload (p : Plugin S) (s : S) : UnloadOutcome S :=
  effectsUnload p.effects s

theorem plugin_exact_unload (p : Plugin S) (h : p.Exact) (s : S) :
    p.unload (p.apply s) = .restored s := by
  have hany : effectsHaveIrreversible p.effects = false := by
    simpa [Plugin.hasIrreversible] using Plugin.hasIrreversible_eq_false p h
  have hcomp : effectsHaveCompensating p.effects = false := by
    simpa [Plugin.hasCompensating] using Plugin.hasCompensating_eq_false p h
  have hrev := Ledger.revert_exact { entries := p.effects } h s
  simp [Plugin.unload, effectsUnload, hany, hcomp, Plugin.apply, hrev]

/-- 含补偿 effect 的插件卸载不会冒充精确还原。 -/
theorem plugin_compensating_unload (p : Plugin S) (s s' : S)
    (hirr : p.hasIrreversible = false) (hcomp : p.hasCompensating = true)
    (hrev : p.revert s = some s') :
    ∃ r, p.unload s = .compensated s' r := by
  have hirr' : effectsHaveIrreversible p.effects = false := by
    simpa [Plugin.hasIrreversible] using hirr
  have hcomp' : effectsHaveCompensating p.effects = true := by
    simpa [Plugin.hasCompensating] using hcomp
  have hrev' : Ledger.revert { entries := p.effects } s = some s' := by
    simpa [Plugin.revert] using hrev
  refine ⟨compensatingResidual p.effects, ?_⟩
  simp [Plugin.unload, effectsUnload, hirr', hcomp', hrev']

/-- 含不可逆 effect 的插件不会返回 `restored`。 -/
theorem plugin_irreversible_not_restored (p : Plugin S) (s : S)
    (h : p.hasIrreversible = true) :
    ∃ r, p.unload s = .irreversible s r := by
  refine ⟨"effect list contains an irreversible effect", ?_⟩
  have h' : effectsHaveIrreversible p.effects = true := by
    simpa [Plugin.hasIrreversible] using h
  simp [Plugin.unload, effectsUnload, h']

/-- 依赖满足：requires 是 provided 的子集。 -/
def Satisfies (required provided : List String) : Prop :=
  ∀ r ∈ required, r ∈ provided

/-- 插件引擎：共享状态 + effect 账本 + 活跃插件 + 已提供能力。 -/
structure Engine (S : Type) where
  state : S
  ledger : Ledger S := {}
  active : List String := []
  provided : List String := []

def Engine.load (e : Engine S) (p : Plugin S) : Engine S :=
  { state := p.apply e.state
    ledger := { entries := e.ledger.entries ++ p.effects }
    active := p.name :: e.active
    provided := p.provides ++ e.provided }

theorem Engine.load_preserves_requires (e : Engine S) (p q : Plugin S)
    (h : Satisfies p.requires e.provided) :
    Satisfies p.requires (e.load q).provided := by
  intro r hr
  exact List.mem_append_right _ (h r hr)

theorem Engine.load_provides (e : Engine S) (p : Plugin S) :
    ∀ x ∈ p.provides, x ∈ (e.load p).provided := by
  intro x hx
  exact List.mem_append_left _ hx

/-- 精确插件在引擎上 load 后再 unload 回到旧 state（只按该插件自己的 effect 链）。 -/
theorem Engine.exact_load_unload (e : Engine S) (p : Plugin S)
    (h : p.Exact) :
    p.revert (p.apply e.state) = some e.state :=
  Ledger.revert_exact { entries := p.effects } h e.state


/-- 引擎级卸载：按插件自己的 effect 链给出诚实结果。 -/
def Engine.unload (e : Engine S) (p : Plugin S) : UnloadOutcome S :=
  p.unload e.state

theorem Engine.exact_unload_outcome (e : Engine S) (p : Plugin S)
    (h : p.Exact) :
    (e.load p).unload p = .restored e.state := by
  simp [Engine.unload, Engine.load, plugin_exact_unload p h e.state]


/-! ## 生命周期状态机 -/

inductive PluginStatus where
  | registered
  | starting
  | active
  | reloading
  | stopping
  | disposed
  | failed
  deriving Repr, DecidableEq

inductive PluginEvent where
  | start
  | activate
  | reload
  | stop
  | dispose
  | fail
  deriving Repr, DecidableEq

/-- 插件运行时：插件本体 + 生命周期状态。 -/
structure PluginRuntime (S : Type) where
  plugin : Plugin S
  status : PluginStatus := .registered

/-- 生命周期转移：非法转移返回 `none`，而不是静默前进。 -/
def PluginRuntime.step (r : PluginRuntime S) (ev : PluginEvent) :
    Option (PluginRuntime S) :=
  match ev, r.status with
  | .start, .registered => some { r with status := .starting }
  | .activate, .starting => some { r with status := .active }
  | .reload, .active => some { r with status := .reloading }
  | .start, .reloading => some { r with status := .starting }
  | .stop, .active => some { r with status := .stopping }
  | .stop, .starting => some { r with status := .stopping }
  | .stop, .reloading => some { r with status := .stopping }
  | .dispose, .stopping => some { r with status := .disposed }
  | .dispose, .registered => some { r with status := .disposed }
  | .fail, .starting => some { r with status := .failed }
  | .fail, .active => some { r with status := .failed }
  | .fail, .reloading => some { r with status := .failed }
  | _, _ => none

theorem step_start_requires_registered_or_reloading (r r' : PluginRuntime S)
    (h : r.step .start = some r') :
    r.status = .registered ∨ r.status = .reloading := by
  cases hs : r.status <;> simp [PluginRuntime.step, hs] at h ⊢

theorem step_activate_requires_starting (r r' : PluginRuntime S)
    (h : r.step .activate = some r') : r.status = .starting := by
  cases hs : r.status <;> simp [PluginRuntime.step, hs] at h ⊢

theorem step_reload_requires_active (r r' : PluginRuntime S)
    (h : r.step .reload = some r') : r.status = .active := by
  cases hs : r.status <;> simp [PluginRuntime.step, hs] at h ⊢

theorem reload_enters_reloading (r r' : PluginRuntime S)
    (h : r.step .reload = some r') : r'.status = .reloading := by
  cases hs : r.status <;> simp [PluginRuntime.step, hs] at h
  subst r'
  rfl

theorem disposed_cannot_activate (r : PluginRuntime S) (r' : PluginRuntime S)
    (h : r.step .activate = some r') : r.status ≠ .disposed := by
  intro hd
  simp [PluginRuntime.step, hd] at h

theorem failed_cannot_activate (r : PluginRuntime S) (r' : PluginRuntime S)
    (h : r.step .activate = some r') : r.status ≠ .failed := by
  intro hf
  simp [PluginRuntime.step, hf] at h

theorem active_cannot_start (r r' : PluginRuntime S)
    (h : r.step .start = some r') : r.status ≠ .active := by
  intro ha
  simp [PluginRuntime.step, ha] at h

/-- 正常停止：active/starting/reloading 只能进入 stopping。 -/
theorem stop_enters_stopping (r r' : PluginRuntime S)
    (h : r.step .stop = some r') :
    r.status = .active ∨ r.status = .starting ∨ r.status = .reloading := by
  cases hs : r.status <;> simp [PluginRuntime.step, hs] at h ⊢

/-! ## 事件 handler：顺序、短路、modify -/

inductive HandlerOutcome (P : Type) where
  | proceed
  | block
  | modify (payload : P)
  deriving Repr

structure Handler (E P : Type) where
  order : Nat
  run : E → P → HandlerOutcome P

namespace Handler

/-- 按列表顺序执行 handler；block 短路，modify 把新 payload 交给后续。 -/
def chain : List (Handler E P) → E → P → HandlerOutcome P
  | [], _, _ => .proceed
  | h :: hs, e, p =>
      match h.run e p with
      | .proceed => chain hs e p
      | .block => .block
      | .modify p' => chain hs e p'

@[simp] theorem chain_nil (e : E) (p : P) :
    chain ([] : List (Handler E P)) e p = .proceed := rfl

theorem chain_block_head (h : Handler E P) (hs : List (Handler E P)) (e : E) (p : P)
    (hb : h.run e p = .block) : chain (h :: hs) e p = .block := by
  simp [chain, hb]

theorem chain_modify_head (h : Handler E P) (hs : List (Handler E P)) (e : E) (p p' : P)
    (hm : h.run e p = .modify p') : chain (h :: hs) e p = chain hs e p' := by
  simp [chain, hm]

theorem chain_continue_head (h : Handler E P) (hs : List (Handler E P)) (e : E) (p : P)
    (hc : h.run e p = .proceed) : chain (h :: hs) e p = chain hs e p := by
  simp [chain, hc]

/-- 生命周期 hook：start/stop/reload 各是一条 handler 链。 -/
structure LifecycleHooks (E P : Type) where
  onStart : List (Handler E P) := []
  onStop : List (Handler E P) := []
  onReload : List (Handler E P) := []

def LifecycleHooks.runStart (h : LifecycleHooks E P) (e : E) (p : P) : HandlerOutcome P :=
  chain h.onStart e p

def LifecycleHooks.runStop (h : LifecycleHooks E P) (e : E) (p : P) : HandlerOutcome P :=
  chain h.onStop e p

def LifecycleHooks.runReload (h : LifecycleHooks E P) (e : E) (p : P) : HandlerOutcome P :=
  chain h.onReload e p

theorem start_hook_block_short_circuits (h : LifecycleHooks E P) (e : E) (p : P)
    (hb : chain h.onStart e p = .block) :
    h.runStart e p = .block := hb

end Handler



/-- 可判定的 requires ⊆ provided。 -/
def satisfies (required provided : List String) : Bool :=
  required.all (fun r => decide (r ∈ provided))

theorem satisfies_true_iff (required provided : List String) :
    satisfies required provided = true ↔ Satisfies required provided := by
  unfold satisfies Satisfies
  rw [List.all_eq_true]
  constructor
  · intro h r hr
    simpa using h r hr
  · intro h r hr
    simp [h r hr]

/-- 只有依赖满足时才激活；否则拒绝，不部分加载。 -/
def Engine.activate (e : Engine S) (p : Plugin S) : Option (Engine S) :=
  if satisfies p.requires e.provided then
    some (e.load p)
  else none

theorem activate_some_requires (e : Engine S) (p : Plugin S) (e' : Engine S)
    (h : e.activate p = some e') : Satisfies p.requires e.provided := by
  unfold Engine.activate at h
  split at h
  · rename_i hs
    exact (satisfies_true_iff p.requires e.provided).mp hs
  · simp at h

/-! ## 嵌套插件：树、展平与生命周期顺序 -/

/-- 嵌套插件树。`node` 是“父 + 子树”，`fork` 是并列子树。 -/
inductive NestedPlugin (S : Type) where
  | leaf (p : Plugin S)
  | node (p : Plugin S) (child : NestedPlugin S)
  | fork (left right : NestedPlugin S)

namespace NestedPlugin

/-- 展平顺序：父在子前；fork 先左后右。 -/
def flatten : NestedPlugin S → List (Plugin S)
  | leaf p => [p]
  | node p c => p :: flatten c
  | fork l r => flatten l ++ flatten r

/-- 嵌套插件自己的 effect 链 = 展平后按顺序拼起来。 -/
def effects (t : NestedPlugin S) : List (Effect S) :=
  t.flatten.flatMap (fun p => p.effects)

def apply (t : NestedPlugin S) (s : S) : S :=
  Ledger.apply { entries := t.effects } s

def revert (t : NestedPlugin S) (s : S) : Option S :=
  Ledger.revert { entries := t.effects } s

theorem effects_exact (t : NestedPlugin S)
    (h : ∀ p ∈ t.flatten, p.Exact) :
    ∀ e ∈ t.effects, e.Exact := by
  intro e he
  unfold effects at he
  rw [List.mem_flatMap] at he
  obtain ⟨p, hp, hep⟩ := he
  exact h p hp e hep

/-- 嵌套插件的精确卸载：所有子插件都是 exact 时，整个树回到前态。 -/
theorem revert_exact (t : NestedPlugin S)
    (h : ∀ p ∈ t.flatten, p.Exact) (s : S) :
    t.revert (t.apply s) = some s :=
  Ledger.revert_exact { entries := t.effects } (effects_exact t h) s

def hasIrreversible : NestedPlugin S → Bool
  | leaf p => p.hasIrreversible
  | node p c => p.hasIrreversible || c.hasIrreversible
  | fork l r => l.hasIrreversible || r.hasIrreversible

def hasCompensating : NestedPlugin S → Bool
  | leaf p => p.hasCompensating
  | node p c => p.hasCompensating || c.hasCompensating
  | fork l r => l.hasCompensating || r.hasCompensating

theorem hasIrreversible_eq_false (t : NestedPlugin S)
    (h : ∀ p ∈ t.flatten, p.Exact) : t.hasIrreversible = false := by
  induction t with
  | leaf p =>
      exact Plugin.hasIrreversible_eq_false p (h p (by simp [flatten]))
  | node p c ih =>
      have hp : p.Exact := h p (by simp [flatten])
      have hc : ∀ q ∈ c.flatten, q.Exact := by
        intro q hq
        exact h q (by simp [flatten, hq])
      simp [hasIrreversible, Plugin.hasIrreversible_eq_false p hp, ih hc]
  | fork l r ihl ihr =>
      have hl : ∀ q ∈ l.flatten, q.Exact := by
        intro q hq
        exact h q (by simp [flatten, hq])
      have hr : ∀ q ∈ r.flatten, q.Exact := by
        intro q hq
        exact h q (by simp [flatten, hq])
      simp [hasIrreversible, ihl hl, ihr hr]

theorem hasCompensating_eq_false (t : NestedPlugin S)
    (h : ∀ p ∈ t.flatten, p.Exact) : t.hasCompensating = false := by
  induction t with
  | leaf p =>
      exact Plugin.hasCompensating_eq_false p (h p (by simp [flatten]))
  | node p c ih =>
      have hp : p.Exact := h p (by simp [flatten])
      have hc : ∀ q ∈ c.flatten, q.Exact := by
        intro q hq
        exact h q (by simp [flatten, hq])
      simp [hasCompensating, Plugin.hasCompensating_eq_false p hp, ih hc]
  | fork l r ihl ihr =>
      have hl : ∀ q ∈ l.flatten, q.Exact := by
        intro q hq
        exact h q (by simp [flatten, hq])
      have hr : ∀ q ∈ r.flatten, q.Exact := by
        intro q hq
        exact h q (by simp [flatten, hq])
      simp [hasCompensating, ihl hl, ihr hr]

/-- 嵌套插件卸载：与单插件一致，按 effect 种类给出诚实结果。 -/
def unload (t : NestedPlugin S) (s : S) : UnloadOutcome S :=
  if t.hasIrreversible then
    .irreversible s "nested plugin contains an irreversible effect"
  else
    match t.revert s with
    | none => .missing
    | some s' =>
        if t.hasCompensating then .compensated s' "" else .restored s'

theorem exact_unload (t : NestedPlugin S)
    (h : ∀ p ∈ t.flatten, p.Exact) (s : S) :
    t.unload (t.apply s) = .restored s := by
  have hany := t.hasIrreversible_eq_false h
  have hcomp := t.hasCompensating_eq_false h
  simp [unload, hany, hcomp, revert_exact t h s]

theorem irreversible_not_restored (t : NestedPlugin S)
    (h : t.hasIrreversible = true) (s : S) :
    ∃ r, t.unload s = .irreversible s r := by
  refine ⟨"nested plugin contains an irreversible effect", ?_⟩
  simp [unload, h]

end NestedPlugin


/-! ## 嵌套生命周期：父不能在子还活着时 dispose -/

inductive RuntimeTree (S : Type) where
  | leaf (r : PluginRuntime S)
  | node (r : PluginRuntime S) (left right : RuntimeTree S)

namespace RuntimeTree

/-- 单个插件的实际启动：start -> activate。 -/
def startRuntime (r : PluginRuntime S) : Option (PluginRuntime S) :=
  match r.step .start with
  | none => none
  | some r1 => r1.step .activate

/-- 单个插件的实际停止：stop -> dispose。 -/
def stopRuntime (r : PluginRuntime S) : Option (PluginRuntime S) :=
  match r.step .stop with
  | none => none
  | some r1 => r1.step .dispose

/-- 树启动：父 start/activate，再左、右子树。 -/
def start : RuntimeTree S → Option (RuntimeTree S)
  | leaf r => (startRuntime r).map RuntimeTree.leaf
  | node r l r2 =>
      match startRuntime r, l.start, r2.start with
      | some r1, some l', some r3 => some (RuntimeTree.node r1 l' r3)
      | _, _, _ => none

/-- 树停止：右、左子树先 stop/dispose，再父。 -/
def stop : RuntimeTree S → Option (RuntimeTree S)
  | leaf r => (stopRuntime r).map RuntimeTree.leaf
  | node r l r2 =>
      match r2.stop, l.stop, stopRuntime r with
      | some r3, some l', some r1 => some (RuntimeTree.node r1 l' r3)
      | _, _, _ => none

theorem step_activate_enters_active (r r' : PluginRuntime S)
    (h : r.step .activate = some r') : r'.status = .active := by
  cases hs : r.status <;> simp [PluginRuntime.step, hs] at h
  · subst r'
    rfl


theorem step_dispose_enters_disposed (r r' : PluginRuntime S)
    (h : r.step .dispose = some r') : r'.status = .disposed := by
  cases hs : r.status <;> simp [PluginRuntime.step, hs] at h
  · subst r'; rfl
  · subst r'; rfl

theorem stopRuntime_disposed (r r' : PluginRuntime S)
    (h : stopRuntime r = some r') : r'.status = .disposed := by
  unfold stopRuntime at h
  cases hs : r.step .stop with
  | none => simp [hs] at h
  | some r1 =>
      simp [hs] at h
      exact step_dispose_enters_disposed r1 r' h

theorem startRuntime_active (r r' : PluginRuntime S)
    (h : startRuntime r = some r') : r'.status = .active := by
  unfold startRuntime at h
  cases hs : r.step .start with
  | none => simp [hs] at h
  | some r1 =>
      simp [hs] at h
      exact step_activate_enters_active r1 r' h


/-- 树上是否所有插件都已 active。 -/
def allActive : RuntimeTree S → Bool
  | leaf r => decide (r.status = .active)
  | node r l r2 => decide (r.status = .active) && l.allActive && r2.allActive


theorem start_allActive : ∀ (t : RuntimeTree S) (t' : RuntimeTree S),
    t.start = some t' → t'.allActive = true := by
  intro t
  induction t with
  | leaf r =>
      intro t' h
      unfold RuntimeTree.start at h
      cases hs : startRuntime r with
      | none => simp [hs] at h
      | some r' =>
          simp [hs] at h
          subst h
          simp [RuntimeTree.allActive, startRuntime_active r r' hs]
  | node r l r2 ihl ihr =>
      intro t' h
      unfold RuntimeTree.start at h
      cases hp : startRuntime r with
      | none => simp [hp] at h
      | some r' =>
          cases hl : l.start with
          | none => simp [hp, hl] at h
          | some l' =>
              cases hr : r2.start with
              | none => simp [hp, hl, hr] at h
              | some r'2 =>
                  simp [hp, hl, hr] at h
                  subst h
                  simp [RuntimeTree.allActive, startRuntime_active r r' hp,
                    ihl l' hl, ihr r'2 hr]

theorem start_leaf_active (r r' : PluginRuntime S)
    (h : (RuntimeTree.leaf r).start = some (RuntimeTree.leaf r')) :
    r'.status = .active := by
  simp [RuntimeTree.start] at h
  exact startRuntime_active r r' h


def allDisposed : RuntimeTree S → Bool
  | leaf r => decide (r.status = .disposed)
  | node r l r' =>
      decide (r.status = .disposed) && l.allDisposed && r'.allDisposed

theorem stop_allDisposed : ∀ (t : RuntimeTree S) (t' : RuntimeTree S),
    t.stop = some t' → t'.allDisposed = true := by
  intro t
  induction t with
  | leaf r =>
      intro t' h
      unfold RuntimeTree.stop at h
      cases hs : stopRuntime r with
      | none => simp [hs] at h
      | some r' =>
          simp [hs] at h
          subst h
          simp [RuntimeTree.allDisposed, stopRuntime_disposed r r' hs]
  | node r l r2 ihl ihr =>
      intro t' h
      unfold RuntimeTree.stop at h
      cases hr : r2.stop with
      | none => simp [hr] at h
      | some r'2 =>
          cases hl : l.stop with
          | none => simp [hr, hl] at h
          | some l' =>
              cases hp : stopRuntime r with
              | none => simp [hr, hl, hp] at h
              | some r' =>
                  simp [hr, hl, hp] at h
                  subst h
                  simp [RuntimeTree.allDisposed, stopRuntime_disposed r r' hp,
                    ihl l' hl, ihr r'2 hr]

/-- 父 dispose 前，左右子树必须都已 disposed。 -/
def dispose : RuntimeTree S → Option (RuntimeTree S)
  | leaf r => (r.step .dispose).map RuntimeTree.leaf
  | node r l r' =>
      if l.allDisposed && r'.allDisposed then
        (r.step .dispose).map (fun r'' => RuntimeTree.node r'' l r')
      else none

theorem dispose_blocked_by_active_left (r : PluginRuntime S)
    (l r' : RuntimeTree S) (h : l.allDisposed = false) :
    (RuntimeTree.node r l r').dispose = none := by
  simp [dispose, h]

theorem dispose_blocked_by_active_right (r : PluginRuntime S)
    (l r' : RuntimeTree S) (h : r'.allDisposed = false) :
    (RuntimeTree.node r l r').dispose = none := by
  simp [dispose, h]


/-- 启动顺序：父 -> 左 -> 右。 -/
def startOrder : RuntimeTree S → List String
  | leaf r => [r.plugin.name]
  | node r l r' => r.plugin.name :: (l.startOrder ++ r'.startOrder)

/-- 停止顺序：右 -> 左 -> 父；是启动顺序的严格逆。 -/
def stopOrder : RuntimeTree S → List String
  | leaf r => [r.plugin.name]
  | node r l r' => r'.stopOrder ++ l.stopOrder ++ [r.plugin.name]

theorem startOrder_node (r : PluginRuntime S) (l r' : RuntimeTree S) :
    (RuntimeTree.node r l r').startOrder =
      r.plugin.name :: (l.startOrder ++ r'.startOrder) := rfl

theorem stopOrder_node (r : PluginRuntime S) (l r' : RuntimeTree S) :
    (RuntimeTree.node r l r').stopOrder =
      r'.stopOrder ++ l.stopOrder ++ [r.plugin.name] := rfl

/-- 子树停止顺序是启动顺序的逆。 -/
theorem stopOrder_eq_reverse_startOrder (t : RuntimeTree S) :
    t.stopOrder = t.startOrder.reverse := by
  induction t with
  | leaf r => rfl
  | node r l r' ihl ihr =>
      simp [stopOrder, startOrder, ihl, ihr, List.reverse_append]


inductive LifecycleEvent where
  | start
  | activate
  | stop
  | dispose
  deriving Repr, DecidableEq

/-- 实际生命周期事件序列：父 start/activate -> 左 -> 右。 -/
def startTrace : RuntimeTree S → List (String × LifecycleEvent)
  | leaf r => [(r.plugin.name, .start), (r.plugin.name, .activate)]
  | node r l r' =>
      (r.plugin.name, .start) :: (r.plugin.name, .activate) ::
        (l.startTrace ++ r'.startTrace)

/-- 停止事件序列：右 -> 左 -> 父 stop/dispose。 -/
def stopTrace : RuntimeTree S → List (String × LifecycleEvent)
  | leaf r => [(r.plugin.name, .stop), (r.plugin.name, .dispose)]
  | node r l r' =>
      r'.stopTrace ++ l.stopTrace ++
        [(r.plugin.name, .stop), (r.plugin.name, .dispose)]

theorem startTrace_node (r : PluginRuntime S) (l r' : RuntimeTree S) :
    (RuntimeTree.node r l r').startTrace =
      (r.plugin.name, .start) :: (r.plugin.name, .activate) ::
        (l.startTrace ++ r'.startTrace) := rfl

theorem stopTrace_node (r : PluginRuntime S) (l r' : RuntimeTree S) :
    (RuntimeTree.node r l r').stopTrace =
      r'.stopTrace ++ l.stopTrace ++
        [(r.plugin.name, .stop), (r.plugin.name, .dispose)] := rfl

end RuntimeTree

end Harness.Plugin
