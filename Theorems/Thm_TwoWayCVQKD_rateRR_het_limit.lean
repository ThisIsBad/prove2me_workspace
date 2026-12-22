import Mathlib
import Definitions.Def_TwoWayCVQKD_rateRR
import Definitions.Def_TwoWayCVQKD_bVar
import Definitions.Def_QAlgorithms_Papers_Independent_Information100_P49
open QAlgorithms.Papers.Independent.Information100.P49 (symplecticEntropy)
open Filter
open scoped Topology

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, Eq. (46), p.8: the asymptotic rate
`R◀[Het]` for `T ≠ 0, 1` and `V ≫ 1`.

**Formalization Note** The rate is computed from the model at each `V`; the limit is `V → ∞`. -/
theorem rateRR_het_limit (T W : ℝ) (hT0 : 0 < T) (hT1 : T < 1) (hW : 1 ≤ W) :
    Tendsto (fun V : ℝ => rateRR .het V T W) atTop
      (𝓝 (Real.log (2 * T / (Real.exp 1 * (1 - T) * (1 + bVar T W 1))) +
        symplecticEntropy ((1 - T + bVar T W 1) / T) - symplecticEntropy W)) := by sorry

end TwoWayCVQKD

