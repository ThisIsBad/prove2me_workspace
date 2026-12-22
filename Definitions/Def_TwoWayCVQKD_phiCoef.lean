import Mathlib

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, Eq. (19), p.7:
`φ := [T(W² - 1)]^{1/2}`. -/
noncomputable def phiCoef (T W : ℝ) : ℝ :=
  Real.sqrt (T * (W ^ 2 - 1))

end TwoWayCVQKD
