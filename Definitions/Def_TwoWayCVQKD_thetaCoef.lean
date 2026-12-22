import Mathlib

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, Eq. (20), p.7:
`θ := [(1 - T)(W² - 1)]^{1/2}`. -/
noncomputable def thetaCoef (T W : ℝ) : ℝ :=
  Real.sqrt ((1 - T) * (W ^ 2 - 1))

end TwoWayCVQKD
