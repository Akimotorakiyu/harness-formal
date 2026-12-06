import Harness.Persistence

/-!
# 事务日志、幂等、隔离级别与恢复

抽象模型：

- 每条日志有唯一 `id`；
- `apply` 先检查 `applied`，重复条目不会二次生效；
- `recover` 只回放 `committed` 条目；
- 隔离级别用枚举表示，`serializable` 禁止脏读。

不建模真实数据库的锁、MVCC、WAL 格式。
-/

namespace Harness.Transaction

structure LogEntry where
  id : Nat
  payload : Nat
  deriving Repr, DecidableEq

structure TxState where
  value : Nat := 0
  applied : List Nat := []
  deriving Repr, DecidableEq

def TxState.apply (s : TxState) (e : LogEntry) : TxState :=
  if e.id ∈ s.applied then s
  else { value := s.value + e.payload, applied := e.id :: s.applied }

theorem apply_idempotent (s : TxState) (e : LogEntry) :
    (s.apply e).apply e = s.apply e := by
  unfold TxState.apply
  by_cases h : e.id ∈ s.applied
  · simp [h]
  · simp [h, List.mem_cons]


theorem mem_applied_apply (s : TxState) (e : LogEntry) :
    e.id ∈ (s.apply e).applied := by
  unfold TxState.apply
  by_cases h : e.id ∈ s.applied
  · simp [h]
  · simp [h]

theorem apply_dup_id (s : TxState) (e1 e2 : LogEntry)
    (h : e1.id = e2.id) :
    (s.apply e1).apply e2 = s.apply e1 := by
  have hmem : e2.id ∈ (s.apply e1).applied := by
    simpa [h] using mem_applied_apply s e1
  unfold TxState.apply at hmem ⊢
  rw [ite_eq_left hmem]

inductive IsoLevel where
  | readUncommitted
  | readCommitted
  | repeatableRead
  | serializable
  deriving Repr, DecidableEq

def allowsDirtyRead : IsoLevel → Bool
  | .readUncommitted => true
  | _ => false

theorem serializable_no_dirty_read :
    allowsDirtyRead .serializable = false := rfl


def allowsNonRepeatableRead : IsoLevel → Bool
  | .readUncommitted => true
  | .readCommitted => true
  | _ => false

def allowsPhantomRead : IsoLevel → Bool
  | .readUncommitted => true
  | .readCommitted => true
  | .repeatableRead => true
  | .serializable => false

theorem serializable_no_nonrepeatable_read :
    allowsNonRepeatableRead .serializable = false := rfl

theorem serializable_no_phantom_read :
    allowsPhantomRead .serializable = false := rfl


/-- 隔离强度排序：serializable 最强。 -/
def IsoLevel.strength : IsoLevel → Nat
  | .readUncommitted => 0
  | .readCommitted => 1
  | .repeatableRead => 2
  | .serializable => 3

theorem serializable_strongest (l : IsoLevel) :
    IsoLevel.strength l ≤ IsoLevel.strength .serializable := by
  cases l <;> simp [IsoLevel.strength]


theorem readUncommitted_allows_dirty :
    allowsDirtyRead .readUncommitted = true := rfl

theorem serializable_no_anomalies :
    allowsDirtyRead .serializable = false ∧
      allowsNonRepeatableRead .serializable = false ∧
      allowsPhantomRead .serializable = false :=
  ⟨rfl, rfl, rfl⟩

structure Txn where
  id : Nat
  payload : Nat
  committed : Bool := false
  deriving Repr, DecidableEq

def recover (log : List Txn) : List Txn :=
  log.filter (fun t => t.committed)

theorem recover_only_committed (log : List Txn) :
    ∀ t ∈ recover log, t.committed = true := by
  intro t ht
  unfold recover at ht
  rw [List.mem_filter] at ht
  exact ht.2

theorem recover_idempotent (log : List Txn) :
    recover (recover log) = recover log := by
  unfold recover
  rw [List.filter_filter]
  simp


theorem recover_append (l1 l2 : List Txn) :
    recover (l1 ++ l2) = recover l1 ++ recover l2 := by
  unfold recover
  simp


theorem recover_sublist (log : List Txn) :
    (recover log).Sublist log := by
  unfold recover
  exact List.filter_sublist

end Harness.Transaction
