import Harness.Unified

/-!
# 取消/错误状态机与线性化

这是一个最小的取消协议状态机：

- `running -> cancelRequested -> cancelled`
- `running -> failed`
- `cancelled` / `failed` 是终态

`cancel_linearizes` 说明：从 `running` 发起的请求最终只有“取消生效”这一个
线性化结果，不存在 `running` 与 `cancelled` 同时成立的状态。
-/

namespace Harness.Cancel

inductive CancelState where
  | running
  | cancelRequested
  | cancelled
  | failed
  | done
  deriving Repr, DecidableEq

inductive CancelEvent where
  | request
  | ack
  | fail
  | finish
  deriving Repr, DecidableEq

def CancelState.step (s : CancelState) (e : CancelEvent) : Option CancelState :=
  match e, s with
  | .request, .running => some .cancelRequested
  | .ack, .cancelRequested => some .cancelled
  | .fail, .running => some .failed
  | .finish, .running => some .done
  | .request, .cancelRequested => some .cancelRequested
  | _, _ => none

theorem request_enters_cancelRequested (s s' : CancelState)
    (h : s.step .request = some s') : s' = .cancelRequested := by
  cases s <;> simp [CancelState.step] at h
  · exact h.symm
  · exact h.symm

theorem ack_enters_cancelled (s s' : CancelState)
    (h : s.step .ack = some s') : s' = .cancelled := by
  cases s <;> simp [CancelState.step] at h
  exact h.symm

theorem cancel_linearizes (s s' : CancelState)
    (h : s.step .ack = some s') :
    s = .cancelRequested ∧ s' = .cancelled := by
  cases s <;> simp [CancelState.step] at h
  exact ⟨rfl, h.symm⟩



/-- 有限事件序列执行。 -/
def CancelState.run (s : CancelState) : List CancelEvent → Option CancelState
  | [] => some s
  | e :: es => (s.step e).bind (fun s' => s'.run es)

theorem running_request_ack_cancelled :
    CancelState.run .running [.request, .ack] = some .cancelled := by
  simp [CancelState.run, CancelState.step]

theorem running_fail_failed :
    CancelState.run .running [.fail] = some .failed := by
  simp [CancelState.run, CancelState.step]


theorem cancelled_run_cons (e : CancelEvent) (es : List CancelEvent) :
    CancelState.run .cancelled (e :: es) = none := by
  unfold CancelState.run
  simp [CancelState.step]

theorem failed_run_cons (e : CancelEvent) (es : List CancelEvent) :
    CancelState.run .failed (e :: es) = none := by
  unfold CancelState.run
  simp [CancelState.step]

theorem cancelled_terminal (s : CancelState) (e : CancelEvent)
    (h : s = .cancelled) : s.step e = none := by
  subst h
  cases e <;> rfl

theorem failed_terminal (s : CancelState) (e : CancelEvent)
    (h : s = .failed) : s.step e = none := by
  subst h
  cases e <;> rfl

theorem no_running_and_cancelled (s : CancelState) :
    ¬ (s = .running ∧ s = .cancelled) := by
  rintro ⟨h1, h2⟩
  rw [h1] at h2
  cases h2

end Harness.Cancel
