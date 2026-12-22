import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Frontier30_P08
import Definitions.Def_TwoWayCVQKD_twoWayBackward
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex)

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, Eq. (74), p.9: Eve's quantum
variables `Ŷ_E := (Q̂_E₁', P̂_E₁', Q̂_E₁'', P̂_E₁'', Q̂_E₂', P̂_E₂', Q̂_E₂'', P̂_E₂'')`. -/
noncomputable def twoWayEve (T : ℝ) : QuadratureIndex 4 → TwoWaySrc → ℝ :=
  fun i => ![(twoWayForward T i.2).2, Pi.single (Sum.inr (Sum.inr (Sum.inl (1, i.2)))) 1,
    (twoWayBackward T i.2).2, Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inl (1, i.2))))) 1] i.1

end TwoWayCVQKD
