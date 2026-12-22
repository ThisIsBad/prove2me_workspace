import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Frontier30_P08
import Definitions.Def_TwoWayCVQKD_crossCov
import Definitions.Def_TwoWayCVQKD_condCov
import Definitions.Def_TwoWayCVQKD_gaussEntropy
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex)

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, Eq. (8), p.6:
`I(X_K : E) := H(E) - H(E|X_K)`, with `H(E) = S(ρ_E)` the entropy of Eve's Gaussian state and
`H(E|X_K)` the entropy of her state conditioned on the classical variable `X_K`.

**Formalization Note** `eve` lists Eve's `n` modes as linear combinations of the sources. The
conditional state has covariance matrix `condCov`. -/
noncomputable def holevoInfo {S κ : Type*} [Fintype S] [Fintype κ] [DecidableEq κ] {n : ℕ}
    (Sg : Matrix S S ℝ) (eve : QuadratureIndex n → S → ℝ) (x : κ → S → ℝ) : ℝ :=
  gaussEntropy (crossCov Sg eve eve) - gaussEntropy (condCov Sg eve x)

end TwoWayCVQKD
