import Mathlib

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, Eqs. (12), (14), p.7:
`b_V := (1 - T)W + TV`, with `b₁ = (1 - T)W + T` the case `V = 1`. -/
def bVar (T W V : ℝ) : ℝ :=
  (1 - T) * W + T * V

end TwoWayCVQKD
