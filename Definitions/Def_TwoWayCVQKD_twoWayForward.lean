import Mathlib
import Definitions.Def_TwoWayCVQKD_cloner
import Definitions.Def_TwoWayCVQKD_TwoWaySrc

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, p.8 and Fig. 5 (p.4): quadrature
`k` of the first entangling cloner `(T, W) : C₁ → A₁`. Its inputs are `C₁` and `E₁`, and its outputs
are the perturbed mode `A₁` and Eve's mode `E₁'`. -/
noncomputable def twoWayForward (T : ℝ) (k : Fin 2) : (TwoWaySrc → ℝ) × (TwoWaySrc → ℝ) :=
  cloner T (Pi.single (Sum.inr (Sum.inl (1, k))) 1)
    (Pi.single (Sum.inr (Sum.inr (Sum.inl (0, k)))) 1)

end TwoWayCVQKD
