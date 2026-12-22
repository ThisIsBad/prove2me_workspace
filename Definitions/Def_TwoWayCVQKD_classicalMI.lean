import Mathlib
import Definitions.Def_TwoWayCVQKD_crossCov
import Definitions.Def_TwoWayCVQKD_condCov

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, below Eq. (7), p.6, and p.9:
`I(X_A : X_B) := H(X_B) - H(X_B|X_A)` with `H(X_B) = (1/2) log V(X_B)` and
`H(X_B|X_A) = (1/2) log V(X_B|X_A)`.

**Formalization Note** For a two-component variable `V(X_B)` is the determinant of its covariance
matrix, which is `V(Q_B) V(P_B)` of p.9 because `Q_B` and `P_B` are uncorrelated in every protocol
here. Logarithms are natural; the additive constant of a differential entropy cancels. -/
noncomputable def classicalMI {S ι κ : Type*} [Fintype S] [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (Sg : Matrix S S ℝ) (xA : κ → S → ℝ) (xB : ι → S → ℝ) : ℝ :=
  (1 / 2) * (Real.log (crossCov Sg xB xB).det - Real.log (condCov Sg xB xA).det)

end TwoWayCVQKD
