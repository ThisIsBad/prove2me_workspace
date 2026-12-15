import Mathlib
import Definitions.Def_HarrowThesis_UnitaryGates_Schmidt

open scoped Matrix ComplexOrder ComplexConjugate Kronecker

namespace HarrowThesis.UnitaryGates

/-- **Proposition 2.1 (Schmidt decomposition)**, Harrow, arXiv:quant-ph/0512255v1, pp. 54–55:
the normalisation, dimension bound, uniqueness and minimality clauses. (The existence clause is
the published `QAlgorithms.Papers.Independent.Frontier18.P17.pureState_schmidt`.) For a unit
vector `|ψ⟩ ∈ H_A ⊗ H_B` and any Schmidt decomposition `|ψ⟩ = Σ_{i=1}^m √λ_i |α_i⟩|β_i⟩`
(`λ_i > 0`, orthonormal `α`, `β`):
1. `Σ_i λ_i = 1`;
2. `m ≤ min(dim H_A, dim H_B)`;
3. the number `m` and the coefficients `λ_i` are unique up to ordering: any other Schmidt
   decomposition has `m′ = m` terms and coefficients `λ′ = λ ∘ π` for a bijection `π`;
4. for any decomposition `|ψ⟩ = Σ_{i=1}^l |α′_i⟩|β′_i⟩` (vectors neither orthogonal nor
   normalized), `l ≥ m`; hence the Schmidt number `Sch(ψ)` (least such `l`) equals `m`. -/
theorem proposition_2_1 {X Y : Type} [Fintype X] [Fintype Y] (ψ : X × Y → ℂ)
    (hψ : IsUnitVec ψ) {m : ℕ} (lam : Fin m → ℝ) (α : Fin m → X → ℂ) (β : Fin m → Y → ℂ)
    (hS : IsSchmidtForm ψ lam α β) :
    ∑ i, lam i = 1 ∧
    m ≤ min (Fintype.card X) (Fintype.card Y) ∧
    (∀ (m' : ℕ) (lam' : Fin m' → ℝ) (α' : Fin m' → X → ℂ) (β' : Fin m' → Y → ℂ),
      IsSchmidtForm ψ lam' α' β' → ∃ π : Fin m ≃ Fin m', ∀ i, lam' (π i) = lam i) ∧
    (∀ (l : ℕ) (α' : Fin l → X → ℂ) (β' : Fin l → Y → ℂ),
      ψ = ∑ i, tensorVec (α' i) (β' i) → m ≤ l) ∧
    schmidtNumber ψ = m := by sorry

end HarrowThesis.UnitaryGates

