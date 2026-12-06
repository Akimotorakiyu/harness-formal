import Harness.Framework
import ThirdPartyAnalysis.Pi

/-! Pi 接入通用框架：活动分支就是模型可见上下文。 -/

namespace PiFramework

open Pi

/-- 读取活动分支；写回只替换视图，不改变 store。 -/
def branchLens : Harness.Lens Pi.Session (List Pi.Entry) where
  get s := s.active
  put s b := { s with active := b }
  get_put _ _ := rfl
  put_get _ := rfl

theorem branch_get_put (s : Pi.Session) (b : List Pi.Entry) :
    branchLens.get (branchLens.put s b) = b :=
  Harness.Lens.get_put' branchLens s b

theorem branch_put_get (s : Pi.Session) :
    branchLens.put s (branchLens.get s) = s :=
  Harness.Lens.put_get' branchLens s

/-- 切换分支/压缩只改变视图，store 不变是 Pi 的树不变量。 -/
theorem switch_preserves_store (s : Pi.Session) (b : List Pi.Entry) :
    (branchLens.put s b).store = s.store := rfl

end PiFramework
