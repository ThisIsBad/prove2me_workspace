import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Claimed50_P19
import Definitions.Def_TwoWayCVQKD_modeBlocks
import Definitions.Def_TwoWayCVQKD_zMat
import Definitions.Def_TwoWayCVQKD_eVar
import Definitions.Def_TwoWayCVQKD_phiCoef
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, Eqs. (17), (21), p.7: Eve's
covariance matrix `V_E(Vq, Vp) = [[Δ[e_Vq, e_Vp], φZ], [φZ, W I]]`.

**Formalization Note** This is a display of the paper, used only as the right-hand side of the
milestone `oneWay_output_cms`. The rates do not use it. -/
noncomputable def oneWayEveCM (T W Vq Vp : ℝ) : Cov 2 :=
  modeBlocks ![![Matrix.diagonal ![eVar T W Vq, eVar T W Vp], phiCoef T W • zMat],
    ![phiCoef T W • zMat, W • (1 : Matrix (Fin 2) (Fin 2) ℝ)]]

end TwoWayCVQKD
