import Mathlib

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, Eq. (19), p.7:
`μ := (W - V)[(1 - T)T]^{1/2}`. -/
noncomputable def muCoef (T W V : ℝ) : ℝ :=
  (W - V) * Real.sqrt ((1 - T) * T)

end TwoWayCVQKD
