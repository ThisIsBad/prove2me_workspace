import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Frontier30_P08
import Definitions.Def_TwoWayCVQKD_twoWayBackward
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex)

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, p.8: Bob's two modes: `B₁`,
which he keeps from his EPR pair (mode index `0`), and the output `B₂` of the channel (mode
index `1`). -/
noncomputable def twoWayBob (T : ℝ) : QuadratureIndex 2 → TwoWaySrc → ℝ :=
  fun i => ![Pi.single (Sum.inr (Sum.inl (0, i.2))) 1, (twoWayBackward T i.2).1] i.1

end TwoWayCVQKD
