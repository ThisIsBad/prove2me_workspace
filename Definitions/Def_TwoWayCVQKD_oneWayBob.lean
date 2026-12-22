import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Frontier30_P08
import Definitions.Def_TwoWayCVQKD_oneWayCloner
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex)

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, p.7: the quadratures of the
output mode `B` of the channel. -/
noncomputable def oneWayBob (T : ℝ) : QuadratureIndex 1 → OneWaySrc → ℝ :=
  fun i => (oneWayCloner T i.2).1

end TwoWayCVQKD
