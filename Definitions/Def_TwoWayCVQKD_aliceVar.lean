import Mathlib

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, p.7 and p.8: Alice's two
classical Gaussian variables `{Q_A, P_A}` (`0` for `Q_A`, `1` for `P_A`), the `Fin 2` block of the
source variables of both models. This is `X_A` of the heterodyne protocols. -/
def aliceVar {R : Type*} [DecidableEq R] (k : Fin 2) : Fin 2 ⊕ R → ℝ :=
  Pi.single (Sum.inl k) 1

end TwoWayCVQKD
