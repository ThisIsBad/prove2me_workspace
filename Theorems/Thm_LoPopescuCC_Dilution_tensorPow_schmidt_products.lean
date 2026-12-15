import Mathlib
import Definitions.Def_QAlgorithms_Defs_Basic
import Definitions.Def_LoPopescuCC_Dilution_tensorPowCut
import Definitions.Def_LoPopescuCC_Dilution_productVec
import Definitions.Def_LoPopescuCC_Dilution_typeCount

namespace LoPopescuCC.Dilution

/-- **The Schmidt coefficients of `ψ^N`** (Lo, Popescu, arXiv:quant-ph/9902045v2, Proof of the
Theorem, p. 5: "They have the form a^k b^{N−k} and are, in general, highly degenerate — the
coefficient a^k b^{N−k} appears C(N, k) times"). If `ψ = Σ_{i<k} √λ_i α_i ⊗ β_i` with `(α_i)`,
`(β_i)` orthonormal, then for `x` ranging over strings of `N` labels the product vectors `α_x`,
`β_x` are orthonormal, `ψ^N = Σ_x (∏_j √λ_{x_j}) α_x ⊗ β_x`, the coefficient depends on `x` only
through its count vector, and exactly `N! / ∏_i n_i!` strings have count vector `n`.

**Formalization Note** The page treats `ψ = a|00⟩ + b|11⟩`, calling it the case in which the
general idea "is best understood"; `k = 2`, `√λ_0 = a`, `√λ_1 = b` gives the page's statement. -/
theorem tensorPow_schmidt_products {a b : Type} [Fintype a] [Fintype b] {k : ℕ} (lam : Fin k → ℝ) (hlam : ∀ i, 0 ≤ lam i) (α : Fin k → EuclideanSpace ℂ a) (β : Fin k → EuclideanSpace ℂ b) (hα : Orthonormal ℂ α) (hβ : Orthonormal ℂ β) (ψ : EuclideanSpace ℂ (a × b)) (hψ : ψ = ∑ i, (Real.sqrt (lam i) : ℂ) • QAlgorithms.tensorVec (α i) (β i)) (N : ℕ) : Orthonormal ℂ (fun x : Fin N → Fin k => productVec α x) ∧ Orthonormal ℂ (fun x : Fin N → Fin k => productVec β x) ∧ tensorPowCut ψ N = ∑ x : Fin N → Fin k, ((∏ j, Real.sqrt (lam (x j)) : ℝ) : ℂ) • QAlgorithms.tensorVec (productVec α x) (productVec β x) ∧ (∀ x y : Fin N → Fin k, typeCount x = typeCount y → ∏ j, Real.sqrt (lam (x j)) = ∏ j, Real.sqrt (lam (y j))) ∧ ∀ n : Fin k → ℕ, ∑ i, n i = N → (Finset.univ.filter fun x : Fin N → Fin k => typeCount x = n).card = Nat.multinomial Finset.univ n := by sorry

end LoPopescuCC.Dilution

