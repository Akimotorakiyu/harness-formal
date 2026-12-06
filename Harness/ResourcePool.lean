import Harness.Resource

/-!
# 有限容量资源池：N-slot、等待队列、服务队首

`Harness/Resource.lean` 只建模独占锁。本文件把容量推广到 N：

- `holders.length ≤ capacity` 是核心不变量；
- `admit` 只在有槽时授予；
- `release` 只移除 holder；
- `grantHead` 在有槽时把队首 waiter 转成 holder。

这是“性能测试并发度 / 端口池 / worker slot”的最小模型。
-/

namespace Harness.ResourcePool

open Harness.Resource (AgentId)

structure Pool where
  capacity : Nat
  holders : List AgentId := []
  waiters : List AgentId := []
  deriving Repr, DecidableEq

def Pool.empty (capacity : Nat) : Pool :=
  { capacity := capacity, holders := [], waiters := [] }

def Pool.wf (p : Pool) : Prop :=
  p.holders.length ≤ p.capacity

/-- 有槽且未持有 → 授予；否则拒绝。 -/
def Pool.admit (p : Pool) (a : AgentId) : Option Pool :=
  if a ∈ p.holders then
    none
  else if p.holders.length < p.capacity then
    some { p with holders := p.holders ++ [a] }
  else
    none

/-- 入队；已持有或已在队列中则不变。 -/
def Pool.enqueue (p : Pool) (a : AgentId) : Pool :=
  if a ∈ p.holders ∨ a ∈ p.waiters then p
  else { p with waiters := p.waiters ++ [a] }

/-- 释放一个 holder。 -/
def Pool.release (p : Pool) (a : AgentId) : Option Pool :=
  if a ∈ p.holders then
    some { p with holders := p.holders.erase a }
  else none

/-- 有空槽时服务队首 waiter。 -/
def Pool.grantHead (p : Pool) : Pool :=
  match p.waiters with
  | [] => p
  | w :: ws =>
      if p.holders.length < p.capacity then
        { p with holders := p.holders ++ [w], waiters := ws }
      else p

theorem admit_wf (p p' : Pool) (a : AgentId)
    (_hwf : p.wf) (h : p.admit a = some p') : p'.wf := by
  unfold Pool.admit at h
  by_cases hmem : a ∈ p.holders
  · simp [hmem] at h
  · by_cases hcap : p.holders.length < p.capacity
    · simp [hmem, hcap] at h
      subst h
      unfold Pool.wf
      simp [List.length_append]
      omega
    · simp [hmem, hcap] at h

theorem admitted_length_lt (p p' : Pool) (a : AgentId)
    (h : p.admit a = some p') : p.holders.length < p.capacity := by
  unfold Pool.admit at h
  by_cases hmem : a ∈ p.holders
  · simp [hmem] at h
  · by_cases hcap : p.holders.length < p.capacity
    · exact hcap
    · simp [hmem, hcap] at h

theorem release_wf (p p' : Pool) (a : AgentId)
    (hwf : p.wf) (h : p.release a = some p') : p'.wf := by
  unfold Pool.release at h
  by_cases hmem : a ∈ p.holders
  · simp [hmem] at h
    subst h
    unfold Pool.wf
    unfold Pool.wf at hwf
    rw [List.length_erase]
    simp [hmem]
    omega
  · simp [hmem] at h

theorem grantHead_wf (p : Pool) (hwf : p.wf) : p.grantHead.wf := by
  unfold Pool.grantHead
  split
  · exact hwf
  · split
    · rename_i hslot
      unfold Pool.wf
      simp [List.length_append]
      omega
    · exact hwf

/-- 有槽时，grantHead 把队首转成 holder。 -/

theorem release_capacity (p p' : Pool) (a : AgentId)
    (h : p.release a = some p') : p'.capacity = p.capacity := by
  unfold Pool.release at h
  split at h
  · simp at h
    subst h
    rfl
  · simp at h

theorem grantHead_serves (p : Pool) (w : AgentId) (ws : List AgentId)
    (hw : p.waiters = w :: ws) (hslot : p.holders.length < p.capacity) :
    p.grantHead.holders = p.holders ++ [w] ∧ p.grantHead.waiters = ws := by
  simp [Pool.grantHead, hw, hslot]

/-- 从空池 admit 一个 agent 的形状。 -/
theorem admit_empty_one (a : AgentId) (p' : Pool)
    (h : (Pool.empty 1).admit a = some p') :
    p'.holders = [a] ∧ p'.capacity = 1 := by
  unfold Pool.empty Pool.admit at h
  simp at h
  subst h
  simp

/-- 容量 1 的池子从空开始，不可能同时 admit 两个 agent。 -/
theorem capacity_one_no_two (a b : AgentId) :
    ¬ (∃ p₁ p₂ : Pool,
        (Pool.empty 1).admit a = some p₁ ∧ p₁.admit b = some p₂) := by
  rintro ⟨p₁, p₂, h₁, h₂⟩
  obtain ⟨hholders, hcapacity⟩ := admit_empty_one a p₁ h₁
  have hlt := admitted_length_lt p₁ p₂ b h₂
  rw [hholders, hcapacity] at hlt
  simp at hlt


/-- grantHead 在有槽时严格减少 waiters 长度。 -/
theorem grantHead_progress (p : Pool) (w : AgentId) (ws : List AgentId)
    (hw : p.waiters = w :: ws) (hslot : p.holders.length < p.capacity) :
    p.grantHead.waiters.length < p.waiters.length := by
  simp [Pool.grantHead, hw, hslot]

/-- release 不改变 waiters。 -/
theorem release_waiters (p p' : Pool) (a : AgentId)
    (h : p.release a = some p') : p'.waiters = p.waiters := by
  unfold Pool.release at h
  split at h
  · simp at h
    subst h
    rfl
  · simp at h

/-- release 后空出一个槽位。 -/
theorem release_creates_slot (p p' : Pool) (a : AgentId)
    (hwf : p.wf) (hcap : 0 < p.capacity) (hmem : a ∈ p.holders)
    (h : p.release a = some p') :
    p'.holders.length < p'.capacity := by
  unfold Pool.release at h
  simp [hmem] at h
  subst h
  unfold Pool.wf at hwf
  rw [List.length_erase]
  simp [hmem]
  omega

/-- 一次 release + grantHead 至少服务一个 waiter。 -/
theorem release_service_progress (p p' : Pool) (a w : AgentId) (ws : List AgentId)
    (hwf : p.wf) (hcap : 0 < p.capacity) (hmem : a ∈ p.holders)
    (hrel : p.release a = some p') (hwait : p.waiters = w :: ws) :
    p'.grantHead.waiters.length < p.waiters.length := by
  have hslot := release_creates_slot p p' a hwf hcap hmem hrel
  have hwaiters := release_waiters p p' a hrel
  have hwait' : p'.waiters = w :: ws := by
    rw [hwaiters, hwait]
  have hprog := grantHead_progress p' w ws hwait' hslot
  rw [hwaiters] at hprog
  rw [hwait] at hprog
  rw [hwait]
  exact hprog


inductive RequestResult where
  | granted (p : Pool)
  | queued (p : Pool)

/-- 端到端请求：有槽则 grant，否则 enqueue。 -/
def Pool.request (p : Pool) (a : AgentId) : RequestResult :=
  match p.admit a with
  | some p' => .granted p'
  | none => .queued (p.enqueue a)

theorem request_granted_wf (p p' : Pool) (a : AgentId)
    (hwf : p.wf) (h : p.request a = .granted p') : p'.wf := by
  unfold Pool.request at h
  split at h
  · rename_i p0 hadmit
    simp at h
    subst h
    exact admit_wf p p0 a hwf hadmit
  · simp at h


theorem request_queued_waiters (p p' : Pool) (a : AgentId)
    (h : p.request a = .queued p') :
    p'.waiters = p.waiters ∨ p'.waiters = p.waiters ++ [a] := by
  unfold Pool.request at h
  split at h
  · simp at h
  · rename_i p0 hadmit
    simp at h
    subst h
    unfold Pool.enqueue
    by_cases hmem : a ∈ p.holders ∨ a ∈ p.waiters
    · left; simp [hmem]
    · right; simp [hmem]



theorem enqueue_wf (p : Pool) (a : AgentId) (hwf : p.wf) : (p.enqueue a).wf := by
  by_cases hmem : a ∈ p.holders ∨ a ∈ p.waiters
  · simpa [Pool.enqueue, hmem] using hwf
  · simpa [Pool.enqueue, hmem, Pool.wf] using hwf

theorem request_queued_wf (p p' : Pool) (a : AgentId)
    (hwf : p.wf) (h : p.request a = .queued p') : p'.wf := by
  unfold Pool.request at h
  split at h
  · simp at h
  · rename_i p0 hadmit
    simp at h
    subst h
    exact enqueue_wf p a hwf

/-- 释放并服务队首。 -/
def Pool.service (p : Pool) (a : AgentId) : Option Pool :=
  match p.release a with
  | none => none
  | some p' => some p'.grantHead

theorem service_wf (p p' : Pool) (a : AgentId)
    (hwf : p.wf) (h : p.service a = some p') : p'.wf := by
  unfold Pool.service at h
  split at h
  · simp at h
  · rename_i p0 hrel
    simp at h
    subst h
    apply grantHead_wf
    exact release_wf p p0 a hwf hrel


theorem service_progress (p p' : Pool) (a w : AgentId) (ws : List AgentId)
    (hwf : p.wf) (hcap : 0 < p.capacity) (hmem : a ∈ p.holders)
    (h : p.service a = some p') (hwait : p.waiters = w :: ws) :
    p'.waiters.length < p.waiters.length := by
  unfold Pool.service at h
  cases hrel : p.release a with
  | none => simp [hrel] at h
  | some p0 =>
      simp [hrel] at h
      subst h
      exact release_service_progress p p0 a w ws hwf hcap hmem hrel hwait

/-- 任取一个 holder 释放并服务队首。 -/

def Pool.serviceAny (p : Pool) : Option Pool :=
  match p.holders with
  | [] => none
  | a :: _ => p.service a

theorem serviceAny_progress (p p' : Pool)
    (hwf : p.wf) (hcap : 0 < p.capacity)
    (hwait : ∃ w ws, p.waiters = w :: ws)
    (h : p.serviceAny = some p') :
    p'.waiters.length < p.waiters.length := by
  obtain ⟨w, ws, hw⟩ := hwait
  unfold Pool.serviceAny at h
  cases hh : p.holders with
  | nil => simp [hh] at h
  | cons a as =>
      simp [hh] at h
      have hmem : a ∈ p.holders := by simp [hh]
      exact service_progress p p' a w ws hwf hcap hmem h hw


theorem service_capacity (p p' : Pool) (a : AgentId)
    (h : p.service a = some p') : p'.capacity = p.capacity := by
  unfold Pool.service at h
  split at h
  · simp at h
  · rename_i p0 hrel
    simp at h
    subst h
    have hcap0 := release_capacity p p0 a hrel
    unfold Pool.grantHead
    split
    · exact hcap0
    · by_cases hslot : p0.holders.length < p.capacity
      · simp [hslot, hcap0]
      · simp [hslot, hcap0]

theorem serviceAny_capacity (p p' : Pool)
    (h : p.serviceAny = some p') : p'.capacity = p.capacity := by
  unfold Pool.serviceAny at h
  cases hh : p.holders with
  | nil => simp [hh] at h
  | cons a as =>
      simp [hh] at h
      exact service_capacity p p' a h

theorem serviceAny_waiters_empty (p p' : Pool)
    (h : p.serviceAny = some p') (hw : p.waiters = []) :
    p'.waiters = [] := by
  unfold Pool.serviceAny at h
  cases hh : p.holders with
  | nil => simp [hh] at h
  | cons a as =>
      simp [hh] at h
      unfold Pool.service at h
      split at h
      · simp at h
      · rename_i p0 hrel
        simp at h
        subst h
        have hw0 : p0.waiters = [] := by
          rw [release_waiters p p0 a hrel]
          exact hw
        simp [Pool.grantHead, hw0]

theorem serviceAny_holders_nonempty (p p' : Pool)
    (hwf : p.wf) (hcap : 0 < p.capacity)
    (hwait : ∃ w ws, p.waiters = w :: ws)
    (h : p.serviceAny = some p') : p'.holders ≠ [] := by
  obtain ⟨w, ws, hw⟩ := hwait
  unfold Pool.serviceAny at h
  cases hh : p.holders with
  | nil => simp [hh] at h
  | cons a as =>
      simp [hh] at h
      have hmem : a ∈ p.holders := by simp [hh]
      unfold Pool.service at h
      split at h
      · simp at h
      · rename_i p0 hrel
        simp at h
        subst h
        have hw0 : p0.waiters = w :: ws := by
          rw [release_waiters p p0 a hrel]
          exact hw
        have hslot := release_creates_slot p p0 a hwf hcap hmem hrel
        have hserves := grantHead_serves p0 w ws hw0 hslot
        rw [hserves.1]
        simp

theorem serviceAny_empties_single (p p' : Pool) (w : AgentId)
    (hwf : p.wf) (hcap : 0 < p.capacity)
    (hwait : p.waiters = [w]) (h : p.serviceAny = some p') :
    p'.waiters = [] := by
  have hlt := serviceAny_progress p p' hwf hcap ⟨w, [], hwait⟩ h
  have hlen1 : p.waiters.length = 1 := by rw [hwait]; rfl
  have hlen : p'.waiters.length = 0 := by omega
  exact List.eq_nil_of_length_eq_zero hlen




theorem serviceAny_none_holders_empty (p : Pool)
    (h : p.serviceAny = none) : p.holders = [] := by
  unfold Pool.serviceAny at h
  cases hh : p.holders with
  | nil => rfl
  | cons a as =>
      simp [hh] at h
      unfold Pool.service at h
      simp [Pool.release, hh] at h

theorem serviceAny_some_of_holders (p : Pool) (h : p.holders ≠ []) :
    ∃ p', p.serviceAny = some p' := by
  unfold Pool.serviceAny
  cases hh : p.holders with
  | nil => exact False.elim (h hh)
  | cons a as =>
      have hrel : p.release a = some { p with holders := p.holders.erase a } := by
        unfold Pool.release
        simp [hh]
      refine ⟨{ p with holders := p.holders.erase a }.grantHead, ?_⟩
      unfold Pool.service
      simp [hrel]


theorem serviceAny_wf (p p' : Pool) (hwf : p.wf)
    (h : p.serviceAny = some p') : p'.wf := by
  unfold Pool.serviceAny at h
  cases hh : p.holders with
  | nil => simp [hh] at h
  | cons a as =>
      simp [hh] at h
      exact service_wf p p' a hwf h

def Pool.drain (p : Pool) : Nat → Pool
  | 0 => p
  | n + 1 =>
      match p.serviceAny with
      | none => p
      | some p' => p'.drain n

theorem drain_holders_empty (p : Pool) (n : Nat) (h : p.holders = []) :
    (p.drain n).waiters = p.waiters := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
      unfold Pool.drain
      have hnone : p.serviceAny = none := by
        unfold Pool.serviceAny
        simp [h]
      simp [hnone]

theorem drain_waiters_empty (p : Pool) (n : Nat)
    (hwf : p.wf) (hcap : 0 < p.capacity)
    (hhold : p.holders ≠ [])
    (hwait : p.waiters.length ≤ n) :
    (p.drain n).waiters = [] := by
  induction n generalizing p with
  | zero =>
      have hlen : p.waiters.length = 0 := by omega
      have hnil : p.waiters = [] := List.eq_nil_of_length_eq_zero hlen
      unfold Pool.drain
      exact hnil
  | succ n ih =>
      by_cases hw : p.waiters = []
      · unfold Pool.drain
        cases hs : p.serviceAny with
        | none => exact hw
        | some p' =>
            have hw' := serviceAny_waiters_empty p p' hs hw
            by_cases hh : p'.holders = []
            · rw [drain_holders_empty p' n hh]
              exact hw'
            · have hcap' : 0 < p'.capacity := by
                rw [serviceAny_capacity p p' hs]
                exact hcap
              exact ih p' (serviceAny_wf p p' hwf hs) hcap' hh (by rw [hw']; simp)
      · obtain ⟨w, ws, hw'⟩ := List.exists_cons_of_ne_nil hw
        unfold Pool.drain
        cases hs : p.serviceAny with
        | none => exact False.elim (hhold (serviceAny_none_holders_empty p hs))
        | some p' =>
            have hlt := serviceAny_progress p p' hwf hcap ⟨w, ws, hw'⟩ hs
            have hcap' : 0 < p'.capacity := by
              rw [serviceAny_capacity p p' hs]
              exact hcap
            exact ih p' (serviceAny_wf p p' hwf hs) hcap'
              (serviceAny_holders_nonempty p p' hwf hcap ⟨w, ws, hw'⟩ hs)
              (by omega)


theorem drain_wf (p : Pool) (n : Nat) (hwf : p.wf) : (p.drain n).wf := by
  induction n generalizing p with
  | zero => exact hwf
  | succ n ih =>
      unfold Pool.drain
      cases hs : p.serviceAny with
      | none => exact hwf
      | some p' => exact ih p' (serviceAny_wf p p' hwf hs)

theorem drain_capacity (p : Pool) (n : Nat) : (p.drain n).capacity = p.capacity := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
      unfold Pool.drain
      cases hs : p.serviceAny with
      | none => rfl
      | some p' =>
          rw [ih p', serviceAny_capacity p p' hs]

end Harness.ResourcePool
