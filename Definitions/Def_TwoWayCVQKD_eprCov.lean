import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Frontier30_P08
import Definitions.Def_QAlgorithms_Papers_Independent_Claimed50_P19
import Definitions.Def_TwoWayCVQKD_modeBlocks
import Definitions.Def_TwoWayCVQKD_zMat
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, Eq. (4), p.6: the covariance
matrix of the two-mode squeezed vacuum state (EPR source) of variance `V`,
`V_EPR(V) = [[V I, √(V² - 1) Z], [√(V² - 1) Z, V I]]`.

**Formalization Note** The vacuum covariance matrix is the identity (Eq. (1), `[Ŷ_l, Ŷ_m] = 2iΩ_lm`).
The formula is meant for `V ≥ 1`; every use in this mission has `1 ≤ V` or `V → ∞`. -/
noncomputable def eprCov (V : ℝ) : Cov 2 :=
  modeBlocks ![![V • (1 : Matrix (Fin 2) (Fin 2) ℝ), Real.sqrt (V ^ 2 - 1) • zMat],
    ![Real.sqrt (V ^ 2 - 1) • zMat, V • (1 : Matrix (Fin 2) (Fin 2) ℝ)]]

end TwoWayCVQKD
