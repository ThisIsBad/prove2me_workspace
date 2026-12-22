import Mathlib

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, below Eq. (4), p.6:
`Z := Δ(1, -1)`. -/
def zMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, -1]

end TwoWayCVQKD
