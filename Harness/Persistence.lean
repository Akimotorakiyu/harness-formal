import Harness.Calculus

/-!
# 持久化：事件日志与 replay

状态机可以只保存初始状态 + 事件序列：

```text
replay(log) = foldl apply initial events
```

快照只是 `replay` 的一段前缀；续放剩余事件与全量 replay 一致。
-/

namespace Harness.Persistence

structure EventLog (S E : Type) where
  initial : S
  apply : S → E → S
  events : List E := []

def EventLog.replay (l : EventLog S E) : S :=
  l.events.foldl l.apply l.initial

/-- 追加事件后再 replay = 从当前 replay 继续 foldl。 -/
theorem replay_append (l : EventLog S E) (es : List E) :
    EventLog.replay { l with events := l.events ++ es } =
      es.foldl l.apply l.replay := by
  unfold EventLog.replay
  rw [List.foldl_append]

/-- 单事件 cons 的展开。 -/
theorem replay_cons (l : EventLog S E) (e : E) (es : List E) :
    EventLog.replay { l with events := e :: es } =
      EventLog.replay { l with
        initial := l.apply l.initial e
        events := es } := by
  simp [EventLog.replay]

end Harness.Persistence
