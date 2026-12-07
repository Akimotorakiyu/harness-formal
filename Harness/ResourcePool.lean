import Harness.Resource

/-!
# 有限容量资源池：N-slot、等待队列、服务队首

`Harness/Resource.lean` 只建模独占锁。本文件把容量推广到 N：

- `holders.length ≤ capacity` 是核心不变量；此外还要求
  holders 无重复、waiters 无重复、且 waiter 不会已经持有槽位；
- `admit` 只在有槽时授予，并把该 agent 从等待队列中移除；
- `release` 只移除 holder；
- `grantHead` 在有槽时把队首 waiter 转成 holder；若队首已经持有槽位，
  则丢弃这条陈旧队列项，绝不重复授予；
- `serviceAny` 在 holders 为空但仍有容量时也能直接服务队首 waiter，
  因此 release 清空 holders 后 drain 仍能推进。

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

/-- 池子的良构不变量：容量约束、无重复、队列与持有者不相交。 -/
def Pool.wf (p : Pool) : Prop :=
  p.holders.length ≤ p.capacity ∧
  p.holders.Nodup ∧
  p.waiters.Nodup ∧
  (∀ a, a ∈ p.waiters → a ∉ p.holders)

theorem empty_wf (capacity : Nat) : (Pool.empty capacity).wf := by
  unfold Pool.empty Pool.wf
  simp

theorem wf_length_le_capacity (p : Pool) (h : p.wf) :
    p.holders.length ≤ p.capacity := h.1

theorem wf_holders_nodup (p : Pool) (h : p.wf) : p.holders.Nodup := h.2.1

theorem wf_waiters_nodup (p : Pool) (h : p.wf) : p.waiters.Nodup := h.2.2.1

theorem wf_disjoint (p : Pool) (h : p.wf) :
    ∀ a, a ∈ p.waiters → a ∉ p.holders := h.2.2.2

/-- 有槽且未持有 → 授予，并把该 agent 从 waiters 中移除；否则拒绝。 -/
def Pool.admit (p : Pool) (a : AgentId) : Option Pool :=
  if a ∈ p.holders then
    none
  else if p.holders.length < p.capacity then
    some { p with holders := p.holders ++ [a], waiters := p.waiters.erase a }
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

/-- 有空槽时服务队首 waiter。若队首已持有槽位（陈旧队列项），
    只把它从队列中丢弃，不占新槽。 -/
def Pool.grantHead (p : Pool) : Pool :=
  match p.waiters with
  | [] => p
  | w :: ws =>
      if w ∈ p.holders then
        { p with waiters := ws }
      else if p.holders.length < p.capacity then
        { p with holders := p.holders ++ [w], waiters := ws }
      else p

theorem admit_wf (p p' : Pool) (a : AgentId)
    (hwf : p.wf) (h : p.admit a = some p') : p'.wf := by
  unfold Pool.admit at h
  by_cases hmem : a ∈ p.holders
  · simp [hmem] at h
  · by_cases hcap : p.holders.length < p.capacity
    · simp [hmem, hcap] at h
      subst h
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [List.length_append]
        omega
      · rw [List.nodup_append]
        refine ⟨hwf.2.1, by simp, ?_⟩
        intro x hx y hy
        simp at hy
        subst hy
        exact fun hxy => hmem (hxy ▸ hx)
      · exact hwf.2.2.1.erase a
      · intro b hb
        have hb' : b ≠ a ∧ b ∈ p.waiters :=
          (List.Nodup.mem_erase_iff (l := p.waiters) (b := a) (a := b)
            hwf.2.2.1).1 hb
        intro hcontra
        rw [List.mem_append] at hcontra
        rcases hcontra with hh | hh
        · exact (hwf.2.2.2 b hb'.2) hh
        · simp at hh
          exact hb'.1 hh
    · simp [hmem, hcap] at h

theorem admitted_length_lt (p p' : Pool) (a : AgentId)
    (h : p.admit a = some p') : p.holders.length < p.capacity := by
  unfold Pool.admit at h
  by_cases hmem : a ∈ p.holders
  · simp [hmem] at h
  · by_cases hcap : p.holders.length < p.capacity
    · exact hcap
    · simp [hmem, hcap] at h

/-- admit 授予后，该 agent 不再留在 waiters 中（配合无重复队列）。 -/
theorem admit_removes_waiter (p p' : Pool) (a : AgentId)
    (hwf : p.wf) (h : p.admit a = some p') : a ∉ p'.waiters := by
  unfold Pool.admit at h
  by_cases hmem : a ∈ p.holders
  · simp [hmem] at h
  · by_cases hcap : p.holders.length < p.capacity
    · simp [hmem, hcap] at h
      subst h
      intro hin
      have hpair : a ≠ a ∧ a ∈ p.waiters :=
        (List.Nodup.mem_erase_iff (l := p.waiters) (b := a) (a := a)
          hwf.2.2.1).1 hin
      exact hpair.1 rfl
    · simp [hmem, hcap] at h

theorem admit_holders_nodup (p p' : Pool) (a : AgentId)
    (hwf : p.wf) (h : p.admit a = some p') : p'.holders.Nodup :=
  (admit_wf p p' a hwf h).2.1

theorem admit_waiters_nodup (p p' : Pool) (a : AgentId)
    (hwf : p.wf) (h : p.admit a = some p') : p'.waiters.Nodup :=
  (admit_wf p p' a hwf h).2.2.1

theorem admit_disjoint_waiters_holders (p p' : Pool) (a : AgentId)
    (hwf : p.wf) (h : p.admit a = some p') :
    ∀ b, b ∈ p'.waiters → b ∉ p'.holders :=
  (admit_wf p p' a hwf h).2.2.2

theorem release_wf (p p' : Pool) (a : AgentId)
    (hwf : p.wf) (h : p.release a = some p') : p'.wf := by
  unfold Pool.release at h
  by_cases hmem : a ∈ p.holders
  · simp [hmem] at h
    subst h
    refine ⟨?_, hwf.2.1.erase a, hwf.2.2.1, ?_⟩
    · change (p.holders.erase a).length ≤ p.capacity
      rw [List.length_erase_of_mem hmem]
      have hle : p.holders.length ≤ p.capacity := hwf.1
      omega
    · intro b hb
      intro hcontra
      exact (hwf.2.2.2 b hb) (List.mem_of_mem_erase hcontra)
  · simp [hmem] at h

theorem grantHead_wf (p : Pool) (hwf : p.wf) : p.grantHead.wf := by
  unfold Pool.grantHead
  cases hw : p.waiters with
  | nil => exact hwf
  | cons w ws =>
      unfold Pool.wf at hwf
      rw [hw] at hwf
      dsimp only
      by_cases hmem : w ∈ p.holders
      · rw [ite_eq_left hmem]
        refine ⟨hwf.1, hwf.2.1, ?_, ?_⟩
        · exact (List.nodup_cons.mp hwf.2.2.1).2
        · intro b hb
          exact hwf.2.2.2 b (List.mem_cons_of_mem _ hb)
      · rw [ite_eq_right hmem]
        by_cases hslot : p.holders.length < p.capacity
        · rw [ite_eq_left hslot]
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp [List.length_append]
            omega
          · rw [List.nodup_append]
            refine ⟨hwf.2.1, by simp, ?_⟩
            intro x hx y hy
            simp at hy
            subst hy
            exact fun hxy => hmem (hxy ▸ hx)
          · exact (List.nodup_cons.mp hwf.2.2.1).2
          · intro b hb
            have hbne : b ≠ w := by
              have hnotin := (List.nodup_cons.mp hwf.2.2.1).1
              exact fun hbw => hnotin (hbw ▸ hb)
            intro hcontra
            rw [List.mem_append] at hcontra
            rcases hcontra with hh | hh
            · exact (hwf.2.2.2 b (List.mem_cons_of_mem _ hb)) hh
            · simp at hh
              exact hbne hh
        · rw [ite_eq_right hslot]
          unfold Pool.wf
          rw [hw]
          exact hwf

theorem grantHead_holders_nodup (p : Pool) (hwf : p.wf) :
    p.grantHead.holders.Nodup :=
  (grantHead_wf p hwf).2.1

theorem grantHead_waiters_nodup (p : Pool) (hwf : p.wf) :
    p.grantHead.waiters.Nodup :=
  (grantHead_wf p hwf).2.2.1

theorem grantHead_disjoint_waiters_holders (p : Pool) (hwf : p.wf) :
    ∀ b, b ∈ p.grantHead.waiters → b ∉ p.grantHead.holders :=
  (grantHead_wf p hwf).2.2.2

/-- 队首已经持有槽位时，grantHead 只丢弃陈旧队列项，不重复添加。 -/
theorem grantHead_drops_stale_head (p : Pool) (w : AgentId) (ws : List AgentId)
    (hw : p.waiters = w :: ws) (hmem : w ∈ p.holders) :
    p.grantHead.holders = p.holders ∧ p.grantHead.waiters = ws := by
  simp [Pool.grantHead, hw, hmem]

/-- 有槽且队首未持有槽位时，grantHead 把队首转成 holder。 -/

theorem release_capacity (p p' : Pool) (a : AgentId)
    (h : p.release a = some p') : p'.capacity = p.capacity := by
  unfold Pool.release at h
  split at h
  · simp at h
    subst h
    rfl
  · simp at h

theorem grantHead_serves (p : Pool) (w : AgentId) (ws : List AgentId)
    (hw : p.waiters = w :: ws) (hnotmem : w ∉ p.holders)
    (hslot : p.holders.length < p.capacity) :
    p.grantHead.holders = p.holders ++ [w] ∧ p.grantHead.waiters = ws := by
  simp [Pool.grantHead, hw, hnotmem, hslot]

/-- 良构池中，队首 waiter 不会已经是 holder，因此有槽时必被服务。 -/
theorem grantHead_serves_of_wf (p : Pool) (w : AgentId) (ws : List AgentId)
    (hwf : p.wf) (hw : p.waiters = w :: ws)
    (hslot : p.holders.length < p.capacity) :
    p.grantHead.holders = p.holders ++ [w] ∧ p.grantHead.waiters = ws := by
  refine grantHead_serves p w ws hw ?_ hslot
  intro hmem
  exact (hwf.2.2.2 w (by rw [hw]; simp)) hmem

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


/-- grantHead 在有槽时严格减少 waiters 长度（陈旧队首只会被丢弃）。 -/
theorem grantHead_progress (p : Pool) (w : AgentId) (ws : List AgentId)
    (hw : p.waiters = w :: ws) (hslot : p.holders.length < p.capacity) :
    p.grantHead.waiters.length < p.waiters.length := by
  simp only [Pool.grantHead, hw]
  by_cases hmem : w ∈ p.holders
  · simp [hmem]
  · simp [hmem, hslot]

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
  change (p.holders.erase a).length < p.capacity
  rw [List.length_erase_of_mem hmem]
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
  · have hna_h : a ∉ p.holders := fun hh => hmem (Or.inl hh)
    have hna_w : a ∉ p.waiters := fun hh => hmem (Or.inr hh)
    unfold Pool.enqueue
    rw [ite_eq_right hmem]
    refine ⟨hwf.1, hwf.2.1, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hwf.2.2.1, by simp, ?_⟩
      intro x hx y hy
      simp at hy
      subst hy
      exact fun hxy => hna_w (hxy ▸ hx)
    · intro b hb
      rw [List.mem_append] at hb
      rcases hb with hb | hb
      · exact hwf.2.2.2 b hb
      · simp at hb
        subst hb
        exact hna_h

theorem enqueue_waiters_nodup (p : Pool) (a : AgentId) (hwf : p.wf) :
    (p.enqueue a).waiters.Nodup :=
  (enqueue_wf p a hwf).2.2.1

theorem enqueue_disjoint_waiters_holders (p : Pool) (a : AgentId) (hwf : p.wf) :
    ∀ b, b ∈ (p.enqueue a).waiters → b ∉ (p.enqueue a).holders :=
  (enqueue_wf p a hwf).2.2.2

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

/-- 任取一个 holder 释放并服务队首；若当前没有 holder 但仍有容量且有
    waiter，则直接服务队首（这样 release 清空 holders 后 drain 仍可推进）。 -/
def Pool.serviceAny (p : Pool) : Option Pool :=
  match p.holders with
  | [] =>
      match p.waiters with
      | [] => none
      | _ => some p.grantHead
  | a :: _ => p.service a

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

theorem serviceAny_some_of_waiters_nonempty (p : Pool)
    (hwait : p.waiters ≠ []) : ∃ p', p.serviceAny = some p' := by
  cases hh : p.holders with
  | nil =>
      cases hw : p.waiters with
      | nil => exact False.elim (hwait hw)
      | cons w ws =>
          refine ⟨p.grantHead, ?_⟩
          unfold Pool.serviceAny
          simp [hh, hw]
  | cons a as =>
      exact serviceAny_some_of_holders p (by simp [hh])

theorem serviceAny_progress (p p' : Pool)
    (hwf : p.wf) (hcap : 0 < p.capacity)
    (hwait : ∃ w ws, p.waiters = w :: ws)
    (h : p.serviceAny = some p') :
    p'.waiters.length < p.waiters.length := by
  obtain ⟨w, ws, hw⟩ := hwait
  unfold Pool.serviceAny at h
  cases hh : p.holders with
  | nil =>
      simp [hh, hw] at h
      subst h
      have hslot : p.holders.length < p.capacity := by
        rw [hh]
        exact hcap
      exact grantHead_progress p w ws hw hslot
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
    cases hw : p0.waiters with
    | nil => exact hcap0
    | cons w ws =>
        by_cases hmem : w ∈ p0.holders
        · simpa [hw, hmem] using hcap0
        · by_cases hslot : p0.holders.length < p0.capacity
          · simp [hmem, hslot]
            exact hcap0
          · simp [hmem, hslot]
            exact hcap0

theorem serviceAny_capacity (p p' : Pool)
    (h : p.serviceAny = some p') : p'.capacity = p.capacity := by
  unfold Pool.serviceAny at h
  cases hh : p.holders with
  | nil =>
      cases hw : p.waiters with
      | nil => simp [hh, hw] at h
      | cons w ws =>
          simp [hh, hw] at h
          cases h
          unfold Pool.grantHead
          rw [hw]
          by_cases hmem : w ∈ p.holders
          · simp [hmem]
          · by_cases hslot : p.holders.length < p.capacity
            · simp [hmem, hslot]
            · simp [hmem, hslot]
  | cons a as =>
      simp [hh] at h
      exact service_capacity p p' a h

theorem serviceAny_waiters_empty (p p' : Pool)
    (h : p.serviceAny = some p') (hw : p.waiters = []) :
    p'.waiters = [] := by
  unfold Pool.serviceAny at h
  cases hh : p.holders with
  | nil =>
      simp [hh, hw] at h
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
  | nil =>
      simp [hh, hw] at h
      subst h
      have hslot : p.holders.length < p.capacity := by
        rw [hh]
        exact hcap
      have hnotmem : w ∉ p.holders := by simp [hh]
      have hserves := grantHead_serves p w ws hw hnotmem hslot
      rw [hserves.1]
      simp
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
        have hwf0 := release_wf p p0 a hwf hrel
        have hwmem : w ∈ p0.waiters := by rw [hw0]; simp
        have hnotmem : w ∉ p0.holders := hwf0.2.2.2 w hwmem
        have hslot := release_creates_slot p p0 a hwf hcap hmem hrel
        have hserves := grantHead_serves p0 w ws hw0 hnotmem hslot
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

theorem serviceAny_wf (p p' : Pool) (hwf : p.wf)
    (h : p.serviceAny = some p') : p'.wf := by
  unfold Pool.serviceAny at h
  cases hh : p.holders with
  | nil =>
      cases hw : p.waiters with
      | nil => simp [hh, hw] at h
      | cons w ws =>
          simp [hh, hw] at h
          subst h
          exact grantHead_wf p hwf
  | cons a as =>
      simp [hh] at h
      exact service_wf p p' a hwf h

def Pool.drain (p : Pool) : Nat → Pool
  | 0 => p
  | n + 1 =>
      match p.serviceAny with
      | none => p
      | some p' => p'.drain n

/-- holders 与 waiters 都为空时，drain 保持等待队列为空。 -/
theorem drain_holders_empty (p : Pool) (n : Nat) (h : p.holders = [])
    (hw : p.waiters = []) : (p.drain n).waiters = [] := by
  induction n generalizing p with
  | zero => exact hw
  | succ n ih =>
      unfold Pool.drain
      have hnone : p.serviceAny = none := by
        unfold Pool.serviceAny
        simp [h, hw]
      rw [hnone]
      exact hw

theorem drain_waiters_empty (p : Pool) (n : Nat)
    (hwf : p.wf) (hcap : 0 < p.capacity)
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
            have hcap' : 0 < p'.capacity := by
              rw [serviceAny_capacity p p' hs]
              exact hcap
            exact ih p' (serviceAny_wf p p' hwf hs) hcap' (by rw [hw']; simp)
      · obtain ⟨w, ws, hw'⟩ := List.exists_cons_of_ne_nil hw
        unfold Pool.drain
        cases hs : p.serviceAny with
        | none =>
            obtain ⟨q, hq⟩ := serviceAny_some_of_waiters_nonempty p hw
            rw [hq] at hs
            simp at hs
        | some p' =>
            have hlt := serviceAny_progress p p' hwf hcap ⟨w, ws, hw'⟩ hs
            have hcap' : 0 < p'.capacity := by
              rw [serviceAny_capacity p p' hs]
              exact hcap
            exact ih p' (serviceAny_wf p p' hwf hs) hcap' (by omega)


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

/-- 可执行反例 1：`release 2, release 3, admit 1, grantHead` 之后
    holders 仍无重复，waiters 与 holders 仍不相交。 -/
theorem admit_then_grantHead_no_duplicate
    (p p₁ p₂ p₃ : Pool)
    (hwf : p.wf)
    (h₁ : p.release 2 = some p₁)
    (h₂ : p₁.release 3 = some p₂)
    (h₃ : p₂.admit 1 = some p₃) :
    p₃.grantHead.holders.Nodup ∧
      (∀ b, b ∈ p₃.grantHead.waiters → b ∉ p₃.grantHead.holders) := by
  have hwf₁ := release_wf p p₁ 2 hwf h₁
  have hwf₂ := release_wf p₁ p₂ 3 hwf₁ h₂
  have hwf₃ := admit_wf p₂ p₃ 1 hwf₂ h₃
  exact ⟨grantHead_holders_nodup p₃ hwf₃,
         grantHead_disjoint_waiters_holders p₃ hwf₃⟩

/-- 反例 1 的具体初始池（capacity 4、holders `[2,3,4,5]`、waiters `[1]`）良构。 -/
theorem counterexample1_initial_wf :
    ({ capacity := 4, holders := [2, 3, 4, 5], waiters := [1] } : Pool).wf := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro a ha
  simp at ha
  subst ha
  simp

/-- 反例 1 的具体序列：从 `holders = [2,3,4,5]`、`waiters = [1]` 出发，
    `release 2, release 3, admit 1, grantHead` 不会产生重复的 holder。 -/
theorem counterexample1_no_duplicate
    (p₁ p₂ p₃ : Pool)
    (h₁ : ({ capacity := 4, holders := [2, 3, 4, 5], waiters := [1] } : Pool).release 2 = some p₁)
    (h₂ : p₁.release 3 = some p₂)
    (h₃ : p₂.admit 1 = some p₃) :
    p₃.grantHead.holders.Nodup ∧
      (∀ b, b ∈ p₃.grantHead.waiters → b ∉ p₃.grantHead.holders) :=
  admit_then_grantHead_no_duplicate _ p₁ p₂ p₃ counterexample1_initial_wf h₁ h₂ h₃

/-- 可执行反例 2：capacity 1、holders `[2]`、waiters `[1]`，release 2
    清空 holders 后，`drain 5` 仍能清空 waiters。 -/
theorem release_then_drain_waiters_empty
    (p p' : Pool)
    (hwf : p.wf) (hcap : p.capacity = 1)
    (hwait : p.waiters = [1])
    (hrel : p.release 2 = some p') :
    (p'.drain 5).waiters = [] := by
  have hwf' := release_wf p p' 2 hwf hrel
  have hcap' : 0 < p'.capacity := by
    rw [release_capacity p p' 2 hrel, hcap]
    decide
  have hlen : p'.waiters.length ≤ 5 := by
    rw [release_waiters p p' 2 hrel, hwait]
    simp
  exact drain_waiters_empty p' 5 hwf' hcap' hlen

end Harness.ResourcePool
