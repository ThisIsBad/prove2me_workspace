import Mathlib

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, Eqs. (13), (15), p.7:
`e_V := (1 - T)V + TW`, with `e₁ = (1 - T) + TW` the case `V = 1`. -/
def eVar (T W V : ℝ) : ℝ :=
  (1 - T) * V + T * W

end TwoWayCVQKD
