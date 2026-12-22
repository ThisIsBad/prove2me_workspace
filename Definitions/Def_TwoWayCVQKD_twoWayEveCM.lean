import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Claimed50_P19
import Definitions.Def_TwoWayCVQKD_modeBlocks
import Definitions.Def_TwoWayCVQKD_zMat
import Definitions.Def_TwoWayCVQKD_eVar
import Definitions.Def_TwoWayCVQKD_phiCoef
import Definitions.Def_TwoWayCVQKD_muCoef
import Definitions.Def_TwoWayCVQKD_thetaCoef
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, Eqs. (48), (50)–(53), pp.8–9:
Eve's covariance matrix, the `4 × 4` block matrix with rows `[e_V I, φZ, μ'I, 0]`,
`[φZ, W I, θ'Z, 0]`, `[μ'I, θ'Z, Λ_E(Vq, Vp), φZ]`, `[0, 0, φZ, W I]`, where
`Λ_E(Vq, Vp) := γ I + (1 - T) Δ(Vq, Vp)`, `μ' := -√(1 - T) μ`, `θ' := -√(1 - T) θ` and
`γ := T(1 - T)V + (1 - T)²W + TW`.

**Formalization Note** This is a display of the paper, used only as the right-hand side of the
milestone `twoWay_output_cms`. The rates do not use it. -/
noncomputable def twoWayEveCM (T W V Vq Vp : ℝ) : Cov 4 :=
  modeBlocks
    ![![eVar T W V • (1 : Matrix (Fin 2) (Fin 2) ℝ), phiCoef T W • zMat,
        (-Real.sqrt (1 - T) * muCoef T W V) • (1 : Matrix (Fin 2) (Fin 2) ℝ), 0],
      ![phiCoef T W • zMat, W • (1 : Matrix (Fin 2) (Fin 2) ℝ),
        (-Real.sqrt (1 - T) * thetaCoef T W) • zMat, 0],
      ![(-Real.sqrt (1 - T) * muCoef T W V) • (1 : Matrix (Fin 2) (Fin 2) ℝ),
        (-Real.sqrt (1 - T) * thetaCoef T W) • zMat,
        (T * (1 - T) * V + (1 - T) ^ 2 * W + T * W) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (1 - T) • Matrix.diagonal ![Vq, Vp],
        phiCoef T W • zMat],
      ![0, 0, phiCoef T W • zMat, W • (1 : Matrix (Fin 2) (Fin 2) ℝ)]]

end TwoWayCVQKD
