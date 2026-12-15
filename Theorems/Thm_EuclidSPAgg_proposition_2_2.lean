import Mathlib
import Definitions.Def_SuperPolyak_solutionSet
import Definitions.Def_RBMSensitivity_E
open RBMSensitivity (E)

namespace EuclidSPAgg

/-- **Proposition 2.2** (Jia, *Strategyproof Aggregation in Euclidean Spaces: Rigidity and Median Optimality*, arXiv:2609.19394 (held version, sha256 891e6125…), p.10 (PDF p.12)). Suppose `T : E → E` is continuous and
`‖a − T(a)‖ ≤ ‖a − T(b)‖` for all `a, b ∈ E` (display (2.4)). Then `C = T(E)` is closed and
convex, and `T = P_C`.

**Formalization Note** `T = P_C` is stated as: for every `a`, the nearest-point set of `C` to `a`
is exactly `{T a}` (so the nearest point exists, is unique, and equals `T a`). `d ≥ 1` is the
paper's standing assumption (p.8). -/
theorem proposition_2_2 {d : ℕ} (hd : 1 ≤ d) (T : E d → E d) (hT : Continuous T)
    (hSP : ∀ a b : E d, ‖a - T a‖ ≤ ‖a - T b‖) :
    IsClosed (Set.range T) ∧ Convex ℝ (Set.range T) ∧
      ∀ a : E d, SuperPolyak.nearestPoints (Set.range T) a = {T a} := by sorry

end EuclidSPAgg

