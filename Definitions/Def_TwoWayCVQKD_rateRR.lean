import Mathlib
import Definitions.Def_TwoWayCVQKD_Protocol
import Definitions.Def_TwoWayCVQKD_classicalMI
import Definitions.Def_TwoWayCVQKD_holevoInfo
import Definitions.Def_TwoWayCVQKD_aliceQ
import Definitions.Def_TwoWayCVQKD_oneWaySourceCov
import Definitions.Def_TwoWayCVQKD_oneWayEve
import Definitions.Def_TwoWayCVQKD_oneWayHomBob
import Definitions.Def_TwoWayCVQKD_oneWayHetBob
import Definitions.Def_TwoWayCVQKD_twoWaySourceCov
import Definitions.Def_TwoWayCVQKD_twoWayEve
import Definitions.Def_TwoWayCVQKD_twoWayHomBob
import Definitions.Def_TwoWayCVQKD_twoWayHetBob

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, Eq. (7), p.6: the secret-key
rate in reverse reconciliation, `R◀ := I(X_A : X_B) - I(X_B : E)`, of each individual protocol
under a one-mode Gaussian attack `(T, W)` at modulation `V`.

**Formalization Note** `rateRR p V T W`, computed as `rateDR` with Eve's conditioning variable
`X_B` (Eq. (35)). -/
noncomputable def rateRR : Protocol → ℝ → ℝ → ℝ → ℝ
  | .hom, V, T, W =>
      classicalMI (oneWaySourceCov V W) aliceQ (oneWayHomBob T) -
        holevoInfo (oneWaySourceCov V W) (oneWayEve T) (oneWayHomBob T)
  | .het, V, T, W =>
      classicalMI (oneWaySourceCov V W) aliceVar (oneWayHetBob T) -
        holevoInfo (oneWaySourceCov V W) (oneWayEve T) (oneWayHetBob T)
  | .hom2, V, T, W =>
      classicalMI (twoWaySourceCov (V - 1) V W) aliceQ (twoWayHomBob T) -
        holevoInfo (twoWaySourceCov (V - 1) V W) (twoWayEve T) (twoWayHomBob T)
  | .het2, V, T, W =>
      classicalMI (twoWaySourceCov (V - 1) V W) aliceVar (twoWayHetBob T) -
        holevoInfo (twoWaySourceCov (V - 1) V W) (twoWayEve T) (twoWayHetBob T)

end TwoWayCVQKD
