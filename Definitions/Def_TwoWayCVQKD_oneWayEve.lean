import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Frontier30_P08
import Definitions.Def_TwoWayCVQKD_oneWayCloner
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex)

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, Eq. (36), p.8: Eve's quantum
variables `Ŷ_E := (Q̂_E', P̂_E', Q̂_E'', P̂_E'')`, with mode `E'` from the cloner and mode `E''` the
arm of the EPR pair she keeps. -/
noncomputable def oneWayEve (T : ℝ) : QuadratureIndex 2 → OneWaySrc → ℝ :=
  fun i => ![(oneWayCloner T i.2).2, Pi.single (Sum.inr (Sum.inr (Sum.inl (1, i.2)))) 1] i.1

end TwoWayCVQKD
