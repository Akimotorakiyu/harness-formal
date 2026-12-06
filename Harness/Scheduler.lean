import Harness.Async

/-!
# 调度器与交错执行

`Scheduler.lean` 不重复异步系统定义，而是把已有结果整理成调度层 API：

- `Schedule = Nat → Nat`；
- `Interleaving` 就是 `AsyncSystem.runN` 的执行状态；
- 公平性用 `StrongFair` / `InfinitelyOften`；
- liveness 用 `fair_schedule_reaches`；
- bisimulation 用 `AsyncBisim` / `AsyncBisimCmd`。
-/

namespace Harness.Scheduler

open Harness.Async

abbrev Schedule := Nat → Nat

abbrev Interleaving (S : Type) := AState S

theorem fair_liveness (a : AsyncSystem S C Cmd Cap)
    (sched : Schedule) (i : Nat) (s : AState S)
    (hfair : InfinitelyOften sched i)
    (henabled : ∀ n, a.enabled (a.runN sched n s) i) :
    ∃ n, sched n = i ∧ (a.step (a.runN sched n s) i).isSome :=
  fair_schedule_reaches a sched i s hfair henabled

theorem round_robin_fair (a : AsyncSystem S C Cmd Cap)
    (width i : Nat) (hi : i < width) (s : AState S) :
    StrongFair a (roundRobin width) s i :=
  roundRobin_strongFair a width i hi s


theorem round_robin_liveness (a : AsyncSystem S C Cmd Cap)
    (width i : Nat) (hi : i < width) (s : AState S)
    (henabled : ∀ n, a.enabled (a.runN (roundRobin width) n s) i) :
    ∃ n, roundRobin width n = i ∧
      (a.step (a.runN (roundRobin width) n s) i).isSome :=
  fair_schedule_reaches a (roundRobin width) i s
    (roundRobin_infinitelyOften width i hi) henabled


theorem scheduler_bisim_runN {a₁ a₂ : AsyncSystem S C Cmd Cap}
    {R : Nat → S → S → Prop} {sched : Schedule}
    (h : AsyncBisim a₁ a₂ R) :
    ∀ n s₁ s₂, (∀ i, R i (s₁ i) (s₂ i)) →
      ∀ i, R i ((a₁.runN sched n s₁) i) ((a₂.runN sched n s₂) i) :=
  AsyncBisim.runN h

end Harness.Scheduler
