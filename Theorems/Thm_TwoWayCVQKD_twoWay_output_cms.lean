import Mathlib
import Definitions.Def_TwoWayCVQKD_twoWaySourceCov
import Definitions.Def_TwoWayCVQKD_twoWayBob
import Definitions.Def_TwoWayCVQKD_twoWayEve
import Definitions.Def_TwoWayCVQKD_condCov
import Definitions.Def_TwoWayCVQKD_aliceQ
import Definitions.Def_TwoWayCVQKD_twoWayBobCM
import Definitions.Def_TwoWayCVQKD_twoWayEveCM

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, Eqs. (47)–(53), pp.8–9: for an
arbitrary quadruplet `{Vbar, V, W, T}`, the model of the two-way protocols has Bob's covariance
matrix (47), Eve's (48), and the conditional matrices `V_K|Q_A = V_K(0, Vbar)`,
`V_K|Q_A,P_A = V_K(0, 0)` of (53) for `K = B, E`.

**Formalization Note** Conditional matrices are Schur complements. -/
theorem twoWay_output_cms (Vbar V T W : ℝ) (hVbar : 0 ≤ Vbar) (hV : 1 ≤ V) (hT0 : 0 ≤ T)
    (hT1 : T ≤ 1) (hW : 1 ≤ W) :
    let Sg := twoWaySourceCov Vbar V W
    crossCov Sg (twoWayBob T) (twoWayBob T) = twoWayBobCM T W V Vbar Vbar ∧
    crossCov Sg (twoWayEve T) (twoWayEve T) = twoWayEveCM T W V Vbar Vbar ∧
    condCov Sg (twoWayBob T) aliceQ = twoWayBobCM T W V 0 Vbar ∧
    condCov Sg (twoWayBob T) aliceVar = twoWayBobCM T W V 0 0 ∧
    condCov Sg (twoWayEve T) aliceQ = twoWayEveCM T W V 0 Vbar ∧
    condCov Sg (twoWayEve T) aliceVar = twoWayEveCM T W V 0 0 := by sorry

end TwoWayCVQKD

