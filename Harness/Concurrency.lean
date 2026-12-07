import Harness.Linear

/-!
# 取消、超时与租约围栏

- `CancelSystem`：命令在进入 `step` 前可被取消；取消后 `tick` 停住。
- `Task.expire` 的超时围栏：epoch/token 递增，旧 worker 不能完成。
- 取消与超时都是「活性边界」：取消阻止执行，超时把任务放回或 poison。
-/

namespace Harness.Concurrency

open Harness.Unified
open Harness.Orchestration (AgentId Task)

abbrev OTask := Harness.Orchestration.Task

/-- 带取消门控的 `System`。 -/
structure CancelSystem (S C Cmd Cap) extends System S C Cmd Cap where
  cancel : S → Cmd → Bool
  step_cancelled : ∀ s κ c, cancel s c = true → step s κ c = none

/-- 被取消的命令不会进入 `step`。 -/
theorem cancelled_no_step (m : CancelSystem S C Cmd Cap) (s : S) (κ : Cap) (c : Cmd)
    (h : m.cancel s c = true) : m.step s κ c = none :=
  m.step_cancelled s κ c h

/-- 若当前策略命令被取消，则这一步直接停住。 -/
theorem cancelled_tick_none (m : CancelSystem S C Cmd Cap) (s : S)
    (h : m.cancel s (m.policy (m.view s)) = true) : m.tick s = none := by
  cases hcur : m.current s with
  | none => simp [System.tick, hcur]
  | some κ =>
      have hstep : m.step s κ (m.policy (m.view s)) = none := m.step_cancelled _ _ _ h
      simp [System.tick, hcur, hstep]

/-- 超时后 epoch 前进：旧 worker 的 epoch 不再匹配。 -/
theorem expire_epoch_ne (t : OTask) (hstate : t.state = .claimed) :
    t.expire.epoch ≠ t.epoch := by
  simp [Harness.Orchestration.Task.expire, hstate]

/-- 超时后 token 前进：旧 worker 的 token 不再匹配。 -/
theorem expire_token_ne (t : OTask) (hstate : t.state = .claimed) :
    t.expire.token ≠ t.token := by
  simp [Harness.Orchestration.Task.expire, hstate]

/-- 超时后旧 worker 不能完成：epoch fencing。 -/
theorem old_worker_cannot_complete_after_expire (t : OTask) (a : AgentId) (ok : Bool)
    (hstate : t.state = .claimed) :
    t.expire.complete a t.epoch t.token ok = none := by
  apply Harness.Orchestration.complete_stale_epoch
  exact expire_epoch_ne t hstate

/-- 并发 claim 的互斥：一个 worker claim 后，另一个 worker 不能同时 claim。 -/
theorem concurrent_claim_exclusive (t : OTask) (a b : AgentId) (h : t.canClaim a) :
    ¬ (t.claim a h).canClaim b :=
  Harness.Linear.claim_blocks_other t a b h

/-- 未到 maxAttempts 时超时回到 ready。 -/
theorem timeout_requeues (t : OTask) (hstate : t.state = .claimed)
    (h : t.attempts + 1 < t.maxAttempts) :
    t.expire.state = .ready :=
  Harness.Orchestration.expire_requeue t hstate h

/-- 达到 maxAttempts 后超时变为 blocked（poison）。 -/
theorem timeout_poison (t : OTask) (hstate : t.state = .claimed)
    (h : t.maxAttempts ≤ t.attempts + 1) :
    t.expire.state = .blocked :=
  Harness.Orchestration.expire_poison t hstate h

end Harness.Concurrency
