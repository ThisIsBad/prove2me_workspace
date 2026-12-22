import Mathlib
import Definitions.Def_TwoWayCVQKD_oneWayBob

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, p.7: in `Hom`, Bob's output
variable is `Q_B = Q̂_B`.

**Formalization Note** The paper's alternative quadrature `P̂` gives the same rates by the `Q`/`P`
symmetry of the model. -/
noncomputable def oneWayHomBob (T : ℝ) : Fin 1 → OneWaySrc → ℝ :=
  fun _ => oneWayBob T (0, 0)

end TwoWayCVQKD
