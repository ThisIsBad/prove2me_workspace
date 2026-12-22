import Mathlib

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, p.6 (the correlation matrix)
and pp.7–8 (output variables of the protocols): the covariances between two families of linear
combinations of source variables whose covariance matrix is `Sg`.

**Formalization Note** A variable is its coefficient vector `S → ℝ` over the source variables, so
`crossCov Sg x y i j = xᵢᵀ Sg yⱼ`. Every output of the paper's protocols is such a linear
combination of independent Gaussian sources, and `crossCov Sg x x` is the covariance matrix of the
family `x`. First moments play no role in any quantity of the paper. -/
def crossCov {S ι κ : Type*} [Fintype S] (Sg : Matrix S S ℝ) (x : ι → S → ℝ) (y : κ → S → ℝ) :
    Matrix ι κ ℝ :=
  fun i j => x i ⬝ᵥ (Sg.mulVec (y j))

end TwoWayCVQKD
