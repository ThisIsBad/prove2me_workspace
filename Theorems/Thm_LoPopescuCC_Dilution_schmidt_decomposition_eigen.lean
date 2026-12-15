import Mathlib
import Definitions.Def_QAlgorithms_Defs_Measurement

open scoped Matrix

namespace LoPopescuCC.Dilution

/-- **Schmidt decomposition, with `r ≤ min(p, q)`** (Lo, Popescu, arXiv:quant-ph/9902045v2, footnote
[9], Eq. (11), p. 8). A normalized `ψ ∈ H_A ⊗ H_B` can be written
`ψ = Σ_{i=1}^r √λ_i a_i ⊗ b_i` with `(a_i)`, `(b_i)` orthonormal, `a_i` an eigenvector of
`ρ^A = Tr_B |ψ⟩⟨ψ|` and `b_i` an eigenvector of `ρ^B = Tr_A |ψ⟩⟨ψ|`, both with eigenvalue `λ_i > 0`,
where `r` is the rank of `ρ^A`.

**Formalization Note** `ρ^A` is `QAlgorithms.traceRight (pureDensity ψ)` and `ρ^B` is
`QAlgorithms.traceLeft (pureDensity ψ)`. The footnote prints `r < min(p, q)`, which fails for the
singlet (`p = q = r = 2`); the statement has `r ≤ min(p, q)`. Its existence half is the published
`QAlgorithms.Papers.Independent.Frontier18.P17.pureState_schmidt`. -/
theorem schmidt_decomposition_eigen {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (ψ : EuclideanSpace ℂ (a × b)) (hψ : QAlgorithms.IsState ψ) : ∃ (r : ℕ) (lam : Fin r → ℝ) (α : Fin r → EuclideanSpace ℂ a) (β : Fin r → EuclideanSpace ℂ b), (∀ i, 0 < lam i) ∧ Orthonormal ℂ α ∧ Orthonormal ℂ β ∧ ψ = ∑ i, (Real.sqrt (lam i) : ℂ) • QAlgorithms.tensorVec (α i) (β i) ∧ (∀ i x, (QAlgorithms.traceRight (QAlgorithms.pureDensity ψ) *ᵥ (fun z => α i z)) x = (lam i : ℂ) * α i x) ∧ (∀ i y, (QAlgorithms.traceLeft (QAlgorithms.pureDensity ψ) *ᵥ (fun z => β i z)) y = (lam i : ℂ) * β i y) ∧ r = (QAlgorithms.traceRight (QAlgorithms.pureDensity ψ)).rank ∧ r ≤ min (Fintype.card a) (Fintype.card b) := by sorry

end LoPopescuCC.Dilution

