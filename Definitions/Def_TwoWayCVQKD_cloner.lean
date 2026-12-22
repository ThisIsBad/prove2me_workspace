import Mathlib

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, p.2 and p.7: the beam splitter
of transmission `T` of an entangling cloner, mixing a signal quadrature `a` and Eve's quadrature
`e`. The first output is the transmitted one `√T a + √(1 - T) e`, the second is Eve's
`√T e - √(1 - T) a`.

**Formalization Note** The paper does not print the beam-splitter signs. This choice reproduces its
`μ = (W - V)[(1 - T)T]^{1/2}` of Eq. (19) and `μ'`, `θ'` of Eq. (51). Quadratures are coefficient
vectors over the sources (`crossCov`). -/
noncomputable def cloner {S : Type*} (T : ℝ) (a e : S → ℝ) : (S → ℝ) × (S → ℝ) :=
  (Real.sqrt T • a + Real.sqrt (1 - T) • e, Real.sqrt T • e - Real.sqrt (1 - T) • a)

end TwoWayCVQKD
