import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Claimed50_P19
import Definitions.Def_TwoWayCVQKD_modeBlocks
import Definitions.Def_TwoWayCVQKD_bVar
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, Eqs. (16), (21), p.7: Bob's
covariance matrix `V_B(Vq, Vp) = Δ(b_Vq, b_Vp)`, a function of the variances of the two
quadratures of Alice's signal.

**Formalization Note** This is a display of the paper, used only as the right-hand side of the
milestone `oneWay_output_cms`. The rates do not use it. -/
def oneWayBobCM (T W Vq Vp : ℝ) : Cov 1 :=
  modeBlocks ![![Matrix.diagonal ![bVar T W Vq, bVar T W Vp]]]

end TwoWayCVQKD
