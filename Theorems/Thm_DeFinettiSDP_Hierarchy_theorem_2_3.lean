import Mathlib
import Definitions.Def_WildeQIT_IsDensityOperator
import Definitions.Def_WildeQIT_traceNorm
import Definitions.Def_DeFinettiSDP_Hierarchy_Systems
import Definitions.Def_DeFinettiSDP_Hierarchy_Distortion
open Matrix
open scoped Kronecker ComplexOrder

namespace DeFinettiSDP.Hierarchy

/-- **Theorem 2.3** (arXiv:1810.12197v3, p. 7), de Finetti theorem with linear constraints. Let `ρ`
be a state on `A ⊗ B₁ ⋯ B_{n+1}` (the page's `n` is `n + 1` here), `Λ`, `Γ` linear maps and `X`,
`Y` matrices with `ρ` symmetric with respect to `A`, `(Λ ⊗ I)(ρ) = X ⊗ ρ_{B₁⋯B_{n+1}}` and
`(I ⊗ Γ_{B_{n+1}})(ρ_{B₁⋯B_{n+1}}) = ρ_{B₁⋯B_n} ⊗ Y`. Then there are a probability distribution `p`
and states `σ^i` on `A`, `ω^i` on `B` with `Λ(σ^i) = X`, `Γ(ω^i) = Y`, such that
`‖ρ_{AB₁} − ∑_i p_i σ^i ⊗ ω^i‖₁ ≤ min{f(A,B), f(B|·)} √((2 ln 2) log₂ d_A / (n + 1))`. -/
theorem theorem_2_3 {dA dB cA cB : ℕ} (n : ℕ)
    (ρ : Matrix (Fin dA × (Fin (n + 1) → Fin dB)) (Fin dA × (Fin (n + 1) → Fin dB)) ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ)
    (Λ : Matrix (Fin dA) (Fin dA) ℂ →ₗ[ℂ] Matrix (Fin cA) (Fin cA) ℂ)
    (Γ : Matrix (Fin dB) (Fin dB) ℂ →ₗ[ℂ] Matrix (Fin cB) (Fin cB) ℂ)
    (X : Matrix (Fin cA) (Fin cA) ℂ) (Y : Matrix (Fin cB) (Fin cB) ℂ)
    (hsym : ∀ π : Equiv.Perm (Fin (n + 1)), permB π ρ = ρ)
    (hΛ : applyFirst Λ ρ = X ⊗ₖ trA ρ)
    (hΓ : applyLast Γ (splitLast (trA ρ)) = trLast (trA ρ) ⊗ₖ Y) :
    ∃ (N : ℕ) (p : Fin N → ℝ) (σ : Fin N → Matrix (Fin dA) (Fin dA) ℂ)
      (ω : Fin N → Matrix (Fin dB) (Fin dB) ℂ),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      (∀ i, WildeQIT.IsDensityOperator (σ i) ∧ Λ (σ i) = X) ∧
      (∀ i, WildeQIT.IsDensityOperator (ω i) ∧ Γ (ω i) = Y) ∧
      ENNReal.ofReal (WildeQIT.traceNorm (keepAB1 ρ - ∑ i, (p i : ℂ) • (σ i ⊗ₖ ω i))) ≤
        min (fAB dA dB) (fBside dB) *
          ENNReal.ofReal (Real.sqrt (2 * Real.log 2 * Real.logb 2 (dA : ℝ) / ((n : ℝ) + 1))) := by sorry

end DeFinettiSDP.Hierarchy

