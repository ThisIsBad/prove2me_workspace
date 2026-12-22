import Mathlib
import Definitions.Def_TwoWayCVQKD_aliceVar

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, p.1 and p.7: `X_A = Q_A` in
the protocols `Hom` and `Hom²`, as a one-component family.

**Formalization Note** The paper's alternative `X_A = P_A` gives the same rates by the `Q`/`P`
symmetry of the model. -/
def aliceQ {R : Type*} [DecidableEq R] : Fin 1 → Fin 2 ⊕ R → ℝ :=
  fun _ => aliceVar 0

end TwoWayCVQKD
