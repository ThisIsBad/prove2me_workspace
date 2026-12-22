import Mathlib
import Definitions.Def_TwoWayCVQKD_twoWayBob

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, p.9: in `Hom²`, Bob decodes
`Q_A` by constructing the output variable `Q_B := Q_B₂ - T Q_B₁` from his measurements of `Q̂_B₁`
and `Q̂_B₂`. -/
noncomputable def twoWayHomBob (T : ℝ) : Fin 1 → TwoWaySrc → ℝ :=
  fun _ => twoWayBob T (1, 0) - T • twoWayBob T (0, 0)

end TwoWayCVQKD
