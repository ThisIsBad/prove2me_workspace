import Mathlib
import Definitions.Def_TwoWayCVQKD_crossCov

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, Eqs. (21), (37)–(39), (53),
pp.7–9: the covariance matrix of the family `x` conditioned on the classical Gaussian variables
`y`, namely the residual covariance `V_x - C V_y⁻¹ Cᵀ`, `C = cov(x, y)`, of the optimal linear
estimator of `x` from `y`.

**Formalization Note** This Schur complement is the Loewner-minimal residual of all linear
estimators of Eq. (37), so it attains the minimal entropy `H(E|X_B)` the paper asks for, and for
`y = X_A` it gives the conditional matrices of (21) and (53). `⁻¹` is the matrix inverse, and is
`0` on a singular matrix; for `T ∈ (0, 1)`, `W ≥ 1`, `V > 1` the matrix `V_y` is positive definite
in every use by a rate of this mission. -/
noncomputable def condCov {S ι κ : Type*} [Fintype S] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Sg : Matrix S S ℝ) (x : ι → S → ℝ) (y : κ → S → ℝ) : Matrix ι ι ℝ :=
  crossCov Sg x x - crossCov Sg x y * (crossCov Sg y y)⁻¹ * crossCov Sg y x

end TwoWayCVQKD
