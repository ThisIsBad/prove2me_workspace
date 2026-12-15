import Mathlib
import Definitions.Def_LogNegMonotone_Operations

open scoped Matrix ComplexOrder

noncomputable section

namespace LogNegMonotone

open QAlgorithms QAlgorithms.Papers.Independent.Independent1.P07

/-- arXiv:quant-ph/0505071v2, Lemma (unnumbered, p. 3): the logarithmic negativity is an
entanglement monotone, satisfying Eq. (1), for general trace-preserving completely positive PPT
operations. For every finite family `Ψ_i` of linear maps from operators on `A ⊗ B` to operators
on `A' ⊗ B'` with each `Ψ_i` and each `Γ ∘ Ψ_i ∘ Γ` completely positive and `Σ_i Ψ_i` trace
preserving, and every density matrix `ρ`:
`Σ_{i : p_i > 0} p_i log₂ ‖(Ψ_i(ρ)/p_i)^Γ‖₁ ≤ log₂ ‖ρ^Γ‖₁`, `p_i = tr Ψ_i(ρ)`. -/
theorem lemma_logneg_ppt {A B A' B' ι : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] [Fintype ι]
    (Ψ : ι → Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A' × B') (A' × B') ℂ)
    (hΨ : IsCPPTInstrument Ψ) (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityMatrix ρ) :
    instrumentAverage logNeg (fun i => Ψ i ρ) ≤ logNeg ρ := by sorry

end LogNegMonotone

