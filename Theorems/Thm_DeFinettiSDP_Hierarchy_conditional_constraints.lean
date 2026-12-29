import Mathlib
import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_DeFinettiSDP_Hierarchy_Systems
import Definitions.Def_DeFinettiSDP_Hierarchy_Conditional
open Matrix
open scoped Kronecker ComplexOrder

namespace DeFinettiSDP.Hierarchy

/-- **Linear constraints of the conditional states** (arXiv:1810.12197v3, proof of Theorem 2.3,
p. 8). Let `ρ` on `A ⊗ B₁ ⋯ B_{n+1}` satisfy the hypotheses of Theorem 2.3 (state, symmetric
in the `B`'s with respect to `A`, `(Λ ⊗ I)(ρ) = X ⊗ ρ_{B₁⋯B_{n+1}}`,
`(I ⊗ Γ_{B_{n+1}})(ρ_{B₁⋯B_{n+1}}) = ρ_{B₁⋯B_n} ⊗ Y`), and let `M` be a measurement on `B`. Measure
`B₁, …, B_m` (`m ≤ n`) with `M`; for every outcome string `w` of positive probability the
conditional states satisfy `Λ(ρ_{A|w}) = X` and `Γ(ρ_{B_{m+1}|w}) = Y`. -/
theorem conditional_constraints {dA dB cA cB t n : ℕ}
    (ρ : Matrix (Fin dA × (Fin (n + 1) → Fin dB)) (Fin dA × (Fin (n + 1) → Fin dB)) ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ)
    (Λ : Matrix (Fin dA) (Fin dA) ℂ →ₗ[ℂ] Matrix (Fin cA) (Fin cA) ℂ)
    (Γ : Matrix (Fin dB) (Fin dB) ℂ →ₗ[ℂ] Matrix (Fin cB) (Fin cB) ℂ)
    (X : Matrix (Fin cA) (Fin cA) ℂ) (Y : Matrix (Fin cB) (Fin cB) ℂ)
    (hsym : ∀ π : Equiv.Perm (Fin (n + 1)), permB π ρ = ρ)
    (hΛ : applyFirst Λ ρ = X ⊗ₖ trA ρ)
    (hΓ : applyLast Γ (splitLast (trA ρ)) = trLast (trA ρ) ⊗ₖ Y)
    (M : Fin t → Matrix (Fin dB) (Fin dB) ℂ) (hM : IsPOVM M)
    (m : Fin (n + 1)) (w : Fin m → Fin t) (hw : 0 < pMeas ρ M m w) :
    Λ (condA ρ M m w) = X ∧ Γ (condB ρ M m w) = Y := by sorry

end DeFinettiSDP.Hierarchy

