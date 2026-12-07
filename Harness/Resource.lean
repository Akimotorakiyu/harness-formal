import Harness.Async

/-!
# 竞态资源：独占锁、等待队列、释放转移、有序获取

典型场景：

- 两个子 agent 都要跑性能测试；
- 两个子 agent 都要占用同一个端口；
- 多个任务抢有限 slot。

本文件用 `Lock` 建模独占端口/性能测试槽位：

- 已持有者不能再次 acquire；
- 从空锁出发，两个 agent 不可能同时拿到 grant；
- 只有 owner 能 release；
- release 把槽位转给 waiters 队首；
- 按资源顺序获取不会形成两方互相等待的环。
-/

namespace Harness.Resource

abbrev AgentId := Nat
abbrev ResourceId := Nat

structure Lock where
  owner : Option AgentId := none
  waiters : List AgentId := []
  deriving Repr, DecidableEq

def Lock.empty : Lock := {}

inductive AcquireResult where
  | granted (l : Lock)
  | queued (l : Lock)
  | rejected

/-- 空锁授予；已占用则排队；同一 owner 重复 acquire 拒绝；
    已在队列中的 agent 再次 acquire 不会重复入队。 -/
def Lock.acquire (l : Lock) (a : AgentId) : AcquireResult :=
  match l.owner with
  | none => .granted { l with owner := some a }
  | some b =>
      if b = a then .rejected
      else if a ∈ l.waiters then .queued l
      else .queued { l with waiters := l.waiters ++ [a] }

/-- 只有 owner 能释放；有 waiter 时把锁转给队首。
    转移前先剔除释放者自身，避免把锁又转给正在释放的 owner。 -/
def Lock.release (l : Lock) (a : AgentId) : Option Lock :=
  match l.owner with
  | some b =>
      if b = a then
        let ws := l.waiters.filter (fun w => w ≠ b)
        match ws with
        | [] => some { l with owner := none, waiters := [] }
        | w :: ws' => some { l with owner := some w, waiters := ws' }
      else none
  | none => none

/-- grant 后 owner 就是申请者。 -/
theorem acquire_granted_owner (l l' : Lock) (a : AgentId)
    (h : l.acquire a = .granted l') : l'.owner = some a := by
  unfold Lock.acquire at h
  split at h
  · simp at h
    subst h
    rfl
  · split at h
    · simp at h
    · split at h <;> simp at h

/-- 从空锁出发，两个 agent 不可能都拿到 grant。 -/
theorem exclusive_race_no_two_winners (a b : AgentId) :
    ¬ (∃ l₁ l₂ : Lock,
        Lock.empty.acquire a = .granted l₁ ∧
        l₁.acquire b = .granted l₂) := by
  rintro ⟨l₁, l₂, h₁, h₂⟩
  unfold Lock.empty at h₁
  simp [Lock.acquire] at h₁
  subst l₁
  by_cases hab : a = b
  · simp [Lock.acquire, hab] at h₂
  · simp [Lock.acquire, hab] at h₂

/-- 非 owner release 无效果。 -/
theorem nonowner_release_none (l : Lock) (a : AgentId)
    (h : l.owner ≠ some a) : l.release a = none := by
  unfold Lock.release
  split <;> simp_all

/-- release 必须由 owner 发起。 -/
theorem release_requires_owner (l l' : Lock) (a : AgentId)
    (h : l.release a = some l') : l.owner = some a := by
  by_cases hne : l.owner = some a
  · exact hne
  · have hnone := nonowner_release_none l a hne
    rw [hnone] at h
    cases h

/-- release 把锁转给 waiters 队首；释放者自身不会从队列里被重新授予。 -/
theorem release_transfers_to_head (l l' : Lock) (a w : AgentId) (ws : List AgentId)
    (howner : l.owner = some a) (hw : l.waiters = w :: ws) (hwa : w ≠ a)
    (h : l.release a = some l') :
    l'.owner = some w ∧ l'.waiters = ws.filter (fun x => x ≠ a) := by
  unfold Lock.release at h
  simp [howner, hw, hwa] at h
  subst h
  simp

/-- 已持有者再次 acquire 被拒绝。 -/
theorem holder_cannot_acquire (l : Lock) (a : AgentId)
    (h : l.owner = some a) : l.acquire a = .rejected := by
  simp [Lock.acquire, h]

/-- 已在等待队列中的 agent 再次 acquire 不会重复入队。 -/
theorem acquire_already_waiting (l : Lock) (a b : AgentId)
    (howner : l.owner = some b) (hne : b ≠ a) (hwait : a ∈ l.waiters) :
    l.acquire a = .queued l := by
  simp [Lock.acquire, howner, hne, hwait]

/-- 有其他 owner 时，acquire 只能排队，不可能 grant。 -/
theorem occupied_cannot_grant (l l' : Lock) (a b : AgentId)
    (howner : l.owner = some b) (hneq : b ≠ a)
    (h : l.acquire a = .granted l') : False := by
  by_cases hmem : a ∈ l.waiters
  · simp [Lock.acquire, howner, hneq, hmem] at h
  · simp [Lock.acquire, howner, hneq, hmem] at h

/-- 有序获取：`holds a r1` 且 `waits a r2` 时 `order r1 < order r2`。 -/
structure OrderedWait where
  holds : AgentId → ResourceId → Prop
  waits : AgentId → ResourceId → Prop
  order : ResourceId → Nat
  ordered : ∀ a r₁ r₂, holds a r₁ → waits a r₂ → order r₁ < order r₂

/-- 有序获取不会形成两方互相等待的环。 -/
theorem ordered_no_two_way_deadlock (w : OrderedWait) :
    ¬ (∃ a b r₁ r₂,
        a ≠ b ∧ w.holds a r₁ ∧ w.waits a r₂ ∧
        w.holds b r₂ ∧ w.waits b r₁) := by
  rintro ⟨a, b, r₁, r₂, _, ha₁, ha₂, hb₁, hb₂⟩
  have h₁ := w.ordered a r₁ r₂ ha₁ ha₂
  have h₂ := w.ordered b r₂ r₁ hb₁ hb₂
  omega

end Harness.Resource
