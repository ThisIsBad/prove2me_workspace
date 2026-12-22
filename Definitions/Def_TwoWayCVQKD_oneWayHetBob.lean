import Mathlib
import Definitions.Def_TwoWayCVQKD_oneWayBob

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, Eq. (32), p.7: in `Het`, Bob's
variables are `{Q_B, P_B} = 2^{-1/2} {Q̂_B + Q̂₀, P̂_B - P̂₀}`, with `Q̂₀, P̂₀` belonging to the
vacuum mode `0` of the sources. -/
noncomputable def oneWayHetBob (T : ℝ) : Fin 2 → OneWaySrc → ℝ :=
  ![(Real.sqrt 2)⁻¹ • (oneWayBob T (0, 0) +
      Pi.single (Sum.inr (Sum.inr (Sum.inr (0, 0)))) 1),
    (Real.sqrt 2)⁻¹ • (oneWayBob T (0, 1) -
      Pi.single (Sum.inr (Sum.inr (Sum.inr (0, 1)))) 1)]

end TwoWayCVQKD
