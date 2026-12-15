import Mathlib
import Definitions.Def_HarrowThesis_UnitaryGates_Schmidt

open scoped Matrix ComplexOrder ComplexConjugate Kronecker

namespace HarrowThesis.UnitaryGates

/-- **Lemma 2.3**, Harrow, arXiv:quant-ph/0512255v1, p. 56 (with the normalisation of Eq. (2.2)
corrected to `Tr B_i†B_j = d_B δ_ij`). Let `M ∈ L(H_A ⊗ H_B)` have Schmidt decomposition
`M = Σ_i √λ_i A_i ⊗ B_i` (`λ_i > 0`, `Tr A_i†A_j = d_A δ_ij`, `Tr B_i†B_j = d_B δ_ij`). Then
`|Φ(M)⟩ := (M_{AB} ⊗ I_{A′B′})|Φ_{d_A}⟩_{AA′}|Φ_{d_B}⟩_{BB′}` (`dim A′ = d_A`, `dim B′ = d_B`)
also has Schmidt coefficients `{λ_i}`: `|Φ(M)⟩ = Σ_i √λ_i |a_i⟩_{AA′}|b_i⟩_{BB′}` with orthonormal
`(a_i)`, `(b_i)`. -/
theorem lemma_2_3 {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] (M : Matrix (A × B) (A × B) ℂ) {m : ℕ} (lam : Fin m → ℝ)
    (MA : Fin m → Matrix A A ℂ) (MB : Fin m → Matrix B B ℂ) (hlam : ∀ i, 0 < lam i)
    (hA : ∀ i j, ((MA i)ᴴ * MA j).trace = if i = j then (Fintype.card A : ℂ) else 0)
    (hB : ∀ i j, ((MB i)ᴴ * MB j).trace = if i = j then (Fintype.card B : ℂ) else 0)
    (hM : M = ∑ i, ((Real.sqrt (lam i) : ℝ) : ℂ) • (MA i ⊗ₖ MB i)) :
    ∃ (a : Fin m → A × A → ℂ) (b : Fin m → B × B → ℂ),
      IsSchmidtForm (choiState M) lam a b := by sorry

end HarrowThesis.UnitaryGates

