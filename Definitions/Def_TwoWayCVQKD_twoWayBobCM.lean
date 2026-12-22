import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Claimed50_P19
import Definitions.Def_TwoWayCVQKD_modeBlocks
import Definitions.Def_TwoWayCVQKD_zMat
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, Eqs. (47), (49), (53), pp.8–9:
Bob's covariance matrix `V_B(Vq, Vp) = [[V I, T√(V² - 1) Z], [T√(V² - 1) Z, Λ_B(Vq, Vp)]]`, with
`Λ_B(Vq, Vp) := [T²V + (1 - T²)W] I + T Δ(Vq, Vp)`, where `Vq`, `Vp` are the variances of Alice's
two classical variables.

**Formalization Note** This is a display of the paper, used only as the right-hand side of the
milestone `twoWay_output_cms`. The rates do not use it. -/
noncomputable def twoWayBobCM (T W V Vq Vp : ℝ) : Cov 2 :=
  modeBlocks ![![V • (1 : Matrix (Fin 2) (Fin 2) ℝ), (T * Real.sqrt (V ^ 2 - 1)) • zMat],
    ![(T * Real.sqrt (V ^ 2 - 1)) • zMat,
      (T ^ 2 * V + (1 - T ^ 2) * W) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        T • Matrix.diagonal ![Vq, Vp]]]

end TwoWayCVQKD
