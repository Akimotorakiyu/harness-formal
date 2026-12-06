import Harness.Framework
import ThirdPartyAnalysis.Dsh

/-! DeepSeek Harness 接入通用框架：日志投影 + 可逆插件注册。 -/

namespace DshFramework

open DSH

/-- DSH 的 `toMsg`/`derive` 满足通用 LogAlgebra 的方程。 -/
def logAlgebra : Harness.LogAlgebra DSH.Event DSH.Msg where
  toMsg := DSH.toMsg
  derive := DSH.derive
  derive_nil := rfl
  derive_none := by
    intro e es h
    simp [DSH.derive, h]
  derive_some := by
    intro e es m h
    simp [DSH.derive, h]

/-- 见证律：框架定理直接给出 DSH 的 `derive_witness`。 -/
theorem witness_via_framework (xs : List DSH.Event) (m : DSH.Msg)
    (hm : m ∈ DSH.derive xs) :
    ∃ e, e ∈ xs ∧ DSH.toMsg e = some m :=
  Harness.LogAlgebra.derive_witness logAlgebra xs m hm

/-- 投影对追加同态。 -/
theorem append_via_framework (xs ys : List DSH.Event) :
    DSH.derive (xs ++ ys) = DSH.derive xs ++ DSH.derive ys :=
  Harness.LogAlgebra.derive_append logAlgebra xs ys

/-- 压缩投影 = 被记录的摘要 + 保留段的投影。 -/
theorem projected_via_framework (log : List DSH.Event) (c : Harness.Compaction DSH.Event)
    (m : DSH.Msg) (h : DSH.toMsg c.summary = some m) :
    DSH.derive (Harness.project log c) = m :: DSH.derive (log.drop c.firstKept) :=
  Harness.LogAlgebra.derive_projected logAlgebra log c m h

/-- DSH 的注册表满足通用 RegistryAlgebra。 -/
def registryAlgebra : Harness.RegistryAlgebra DSH.Reg where
  owner := DSH.Reg.owner
  mount := DSH.mount
  unmount := DSH.unmount
  mount_append := DSH.mount_append
  unmount_append := DSH.unmount_append
  unmount_clean := DSH.unmount_of_clean
  lifo := by
    intro p q sp sq base hpq hbase hsp hsq
    exact DSH.lifo_dispose p q hpq sp sq base hbase hsp hsq

/-- LIFO 卸载回到挂载前是框架契约的实例。 -/
theorem lifo_via_framework (p q : Nat) (hpq : p ≠ q)
    (sp sq base : List DSH.Reg)
    (hbase : ∀ r ∈ base, r.owner ≠ p ∧ r.owner ≠ q)
    (hsp : ∀ r ∈ sp, r.owner = p)
    (hsq : ∀ r ∈ sq, r.owner = q) :
    DSH.unmount p (DSH.unmount q (DSH.mount sq (DSH.mount sp base))) = base :=
  registryAlgebra.lifo p q sp sq base hpq hbase hsp hsq

end DshFramework
