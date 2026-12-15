import Mathlib
import Definitions.Def_SustainedComplexity_Qubits
import Definitions.Def_SustainedComplexity_Spectral
import Definitions.Def_SustainedComplexity_Lattice
import Definitions.Def_SustainedComplexity_Thermalization
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace SustainedComplexity

open Classical MeasureTheory Filter

/-- **Lemma S13** (temporal-thermal equivalence from weak ETH). arXiv:2609.26885v2, Lemma S13,
SM p. 31 (PDF 40).

Let `H` be a Hamiltonian with eigenstates `{|μ⟩}` (an orthonormal eigenbasis), `β` an inverse
temperature, `ψ` a pure state and `ε, η > 0`. If `H` satisfies the `(ε, η)`-weak ETH on the region
`A` with respect to `{|⟨μ|ψ⟩|²}_μ`, then `ψ` satisfies `(η + ε/2)`-approximate temporal-thermal
equivalence under `H` on `A`: `½‖tr_{Aᶜ}(ρ_d − g_β)‖₁ ≤ η + ε/2`. -/
theorem lemma_S13 {S : Type*} [Fintype S] [DecidableEq S] (H : Op S)
    (u : Config S → Config S → ℂ) (E : Config S → ℝ) (hu : IsONEigenbasis H u E) (β : ℝ) (ψ : Vec S) (hψ : IsUnitVec ψ)
    (A : Finset S) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η)
    (hETH : WeakETH ε η β H u A (fun μ => ‖braket (u μ) ψ‖ ^ 2)) :
    TemporalThermalEquiv (η + ε / 2) β H u ψ A := by sorry

end SustainedComplexity

