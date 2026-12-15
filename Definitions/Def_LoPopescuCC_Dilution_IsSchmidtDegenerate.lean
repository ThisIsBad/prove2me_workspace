import Mathlib
import Definitions.Def_LoPopescuCC_Dilution_coeffMatrix

namespace LoPopescuCC.Dilution

/-- **`D`-fold degenerate Schmidt coefficients** (Lo, Popescu, arXiv:quant-ph/9902045v2, Lemma, p. 4:
"the Schmidt coefficients … be 2^r-fold degenerate"; Theorem, pp. 4–5: "D = 2^d … degeneracies in
its Schmidt decomposition"; proof of the Theorem, p. 5: "The degeneracies of its Schmidt
coefficients are multiples of"): every nonzero eigenvalue of `M Mᴴ`, where `M` is the coefficient
matrix of `v`, has multiplicity divisible by `D`.

**Formalization Note** These eigenvalues are the squared Schmidt coefficients, and two Schmidt
coefficients agree exactly when their squares do. The value `0` is excluded because it is not a
Schmidt coefficient: its multiplicity on Alice's side is `|a|` minus the Schmidt rank. Exactly
`D`-fold degeneracy is the special case of multiplicity `D`; the divisibility form is what the
proof of the Theorem applies to `u₁`. -/
def IsSchmidtDegenerate {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] (D : ℕ)
    (v : EuclideanSpace ℂ (a × b)) : Prop :=
  ∀ μ : ℝ, μ ≠ 0 →
    D ∣ (Finset.univ.filter fun i =>
      (Matrix.isHermitian_mul_conjTranspose_self (coeffMatrix v)).eigenvalues i = μ).card

end LoPopescuCC.Dilution
