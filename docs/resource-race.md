# 竞态资源：独占锁、等待队列、有序获取

## 0. 场景

两个子 agent 同时想：

- 跑性能测试；
- 占用同一个端口；
- 抢有限的执行槽位。

这类资源的共同点是：**同一时刻只能有一个 owner**。

`Harness/Resource.lean` 用 `Lock` 建模。

## 1. Lock

```lean
structure Lock where
  owner : Option AgentId := none
  waiters : List AgentId := []
```

`acquire`：

- 空锁 → `granted`，owner = 申请者；
- 已占用且 owner 是别人 → `queued`，追加到 waiters（已在队列中则不重复入队）；
- 已占用且 owner 是自己 → `rejected`（不可重入）。

`release`：

- 只有 owner 能释放；
- 有 waiter 时把锁转给队首（先剔除释放者自身，避免自锁转移）；
- 没有 waiter 时清空 owner。

## 2. 竞态互斥

```lean
theorem exclusive_race_no_two_winners (a b : AgentId) :
  ¬ (∃ l₁ l₂,
      Lock.empty.acquire a = .granted l₁ ∧
      l₁.acquire b = .granted l₂)
```

即：从空锁出发，两个 agent 不可能都拿到 grant。

更细的性质：

- `acquire_granted_owner`：grant 后 owner 就是申请者；
- `holder_cannot_acquire`：已持有者再次 acquire 被拒绝；
- `occupied_cannot_grant`：owner 是别人时，acquire 只能排队，不可能 grant；
- `release_requires_owner`：只有 owner 能 release；
- `nonowner_release_none`：非 owner release 无效果；
- `release_transfers_to_head`：release 把锁转给 waiters 队首，且不会把锁转回释放者。

## 3. 有序获取与死锁

两方互相等待的环：

```text
A holds r1, waits r2
B holds r2, waits r1
```

如果所有 agent 按同一资源顺序获取：

```lean
structure OrderedWait where
  holds : AgentId → ResourceId → Prop
  waits : AgentId → ResourceId → Prop
  order : ResourceId → Nat
  ordered : ∀ a r₁ r₂, holds a r₁ → waits a r₂ → order r₁ < order r₂
```

则：

```lean
theorem ordered_no_two_way_deadlock :
  ¬ (∃ a b r₁ r₂,
      a ≠ b ∧ holds a r₁ ∧ waits a r₂ ∧
      holds b r₂ ∧ waits b r₁)
```

证明用 `order r₁ < order r₂` 与 `order r₂ < order r₁` 矛盾。

这证明的是“有序获取排除最简单的两方环”，不是完整的多资源死锁检测。


## 5. N-slot 资源池

`Harness/ResourcePool.lean` 把独占锁推广到有限容量：

```lean
structure Pool where
  capacity : Nat
  holders : List AgentId := []
  waiters : List AgentId := []
```

核心不变量：

```lean
def Pool.wf (p) : Prop :=
  p.holders.length ≤ p.capacity ∧
  p.holders.Nodup ∧ p.waiters.Nodup ∧
  (∀ a, a ∈ p.waiters → a ∉ p.holders)
```

已证：

- `admit_wf`：admit 后 holders 不超过 capacity，并保持去重/不相交；
- `Pool.wf` 现在还要求 holders/waiters 无重复、waiters 与 holders 不相交；
  `release_wf`：release 后仍保持该不变量；
- `grantHead_wf`：grantHead 后仍不超过 capacity；
- `grantHead_serves`：有槽、waiters 非空且队首不是 holder 时，队首变成 holder；
  `grantHead_serves_of_wf` 从 `wf` 推出该前提；
- `capacity_one_no_two`：capacity=1 时从空池 admit 两个 agent 不可能；
- `grantHead_progress`：服务队首严格减少 waiters 长度；
- `release_waiters`：release 不改变 waiters；
- `release_creates_slot`：release 后空出一个槽位；
- `release_service_progress`：一次 release + grantHead 至少服务一个 waiter。

这覆盖了“性能测试并发度”“端口池”“worker slot”这类有限资源。

## 4. 边界

- `Resource.lean` 只建模独占锁；`ResourcePool.lean` 已补 N-slot 容量不变量；
- 没有超时、抢占、优先级继承；
- 没有完整 wait-for graph 环检测；
- 没有真实线程调度/竞态时序；
- 等待队列的公平性只到“队首转移”，没有证明所有 waiter 最终被服务。
