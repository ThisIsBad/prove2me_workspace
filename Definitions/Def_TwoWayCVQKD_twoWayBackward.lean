import Mathlib
import Definitions.Def_TwoWayCVQKD_twoWayForward
import Definitions.Def_TwoWayCVQKD_aliceVar

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, p.8 and Fig. 5 (p.4): quadrature
`k` of the second entangling cloner `(T, W) : A₂ → B₂`. Alice adds `α = (Q_A + iP_A)/2`, so the
quadratures of `A₂` are those of `A₁` plus `Q_A`, `P_A`. The other input is `E₂`, and the outputs
are `B₂` and Eve's mode `E₂'`. -/
noncomputable def twoWayBackward (T : ℝ) (k : Fin 2) : (TwoWaySrc → ℝ) × (TwoWaySrc → ℝ) :=
  cloner T ((twoWayForward T k).1 + aliceVar k)
    (Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, k))))) 1)

end TwoWayCVQKD
