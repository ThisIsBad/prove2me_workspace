import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Frontier30_P08
import Definitions.Def_TwoWayCVQKD_oneWaySourceCov
import Definitions.Def_TwoWayCVQKD_oneWayBob
import Definitions.Def_TwoWayCVQKD_oneWayEve
import Definitions.Def_TwoWayCVQKD_condCov
import Definitions.Def_TwoWayCVQKD_aliceQ
import Definitions.Def_TwoWayCVQKD_oneWayBobCM
import Definitions.Def_TwoWayCVQKD_oneWayEveCM
import Definitions.Def_TwoWayCVQKD_muCoef
import Definitions.Def_TwoWayCVQKD_thetaCoef
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex)

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, Eqs. (12)–(21), p.7: for an
arbitrary triplet `{V, W, T}`, the model of the one-way protocols has Bob's covariance matrix (16),
Eve's (17), the joint matrix of Eve and Bob (18), and the conditional matrices
`V_K|Q_A = V_K(1, V)`, `V_K|Q_A,P_A = V_K(1, 1)` of (21) for `K = B, E`.

**Formalization Note** The joint family `x` lists modes `E', E'', B`. Conditional matrices are
Schur complements. -/
theorem oneWay_output_cms (V T W : ℝ) (hV : 1 ≤ V) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hW : 1 ≤ W) :
    let Sg := oneWaySourceCov V W
    let x : QuadratureIndex 3 → OneWaySrc → ℝ :=
      fun i => ![oneWayEve T (0, i.2), oneWayEve T (1, i.2), oneWayBob T (0, i.2)] i.1
    crossCov Sg (oneWayBob T) (oneWayBob T) = oneWayBobCM T W V V ∧
    crossCov Sg (oneWayEve T) (oneWayEve T) = oneWayEveCM T W V V ∧
    crossCov Sg x x = modeBlocks
      ![![eVar T W V • (1 : Matrix (Fin 2) (Fin 2) ℝ), phiCoef T W • zMat,
          muCoef T W V • (1 : Matrix (Fin 2) (Fin 2) ℝ)],
        ![phiCoef T W • zMat, W • (1 : Matrix (Fin 2) (Fin 2) ℝ), thetaCoef T W • zMat],
        ![muCoef T W V • (1 : Matrix (Fin 2) (Fin 2) ℝ), thetaCoef T W • zMat,
          bVar T W V • (1 : Matrix (Fin 2) (Fin 2) ℝ)]] ∧
    condCov Sg (oneWayBob T) aliceQ = oneWayBobCM T W 1 V ∧
    condCov Sg (oneWayBob T) aliceVar = oneWayBobCM T W 1 1 ∧
    condCov Sg (oneWayEve T) aliceQ = oneWayEveCM T W 1 V ∧
    condCov Sg (oneWayEve T) aliceVar = oneWayEveCM T W 1 1 := by sorry

end TwoWayCVQKD

