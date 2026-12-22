import Mathlib
import Definitions.Def_TwoWayCVQKD_rateDR
import Definitions.Def_QAlgorithms_Papers_Independent_Information100_P49
open QAlgorithms.Papers.Independent.Information100.P49 (symplecticEntropy)
open Filter
open scoped Topology

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, Eqs. (61), (66), p.9: the asymptotic rate
`R▶[Hom²]` for `T ≠ 0, 1` and `V ≫ 1`.

**Formalization Note** The rate is computed from the model at each `V`; the limit is `V → ∞`. -/
theorem rateDR_hom2_limit (T W : ℝ) (hT0 : 0 < T) (hT1 : T < 1) (hW : 1 ≤ W) :
    Tendsto (fun V : ℝ => rateDR .hom2 V T W) atTop
      (𝓝 ((1 / 2) * Real.log (T / (1 - T) ^ 2) - symplecticEntropy W)) := by sorry

end TwoWayCVQKD

