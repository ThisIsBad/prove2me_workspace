import Mathlib
import Definitions.Def_SustainedComplexity_Qubits
import Definitions.Def_SustainedComplexity_Spectral
import Definitions.Def_SustainedComplexity_Lattice
import Definitions.Def_SustainedComplexity_Thermalization
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace SustainedComplexity

open Classical MeasureTheory Filter

/-- **Lemma S15** (temporal-thermal equivalence from a variant of weak ETH).
arXiv:2609.26885v2, Lemma S15, SM p. 34 (PDF 43).

Let `H` be a Hamiltonian with eigenstates `{|μ⟩}` (an orthonormal eigenbasis), `β` an inverse
temperature, and `E` an ensemble of product pure states (any probability law `ν` of the single-qubit
factors) whose first moment `E_{ψ∼E}[|ψ⟩⟨ψ|]` is the Gibbs state `g_β`. Let `q_μ = ⟨μ|g_β|μ⟩` and
`ε, η > 0`. If `∑_μ q_μ (⟨μ|O_A|μ⟩ − tr(O_A g_β))² ≤ η²` (Eq. (204)) for every observable `O_A`
supported in `A` with `‖O_A‖_op ≤ 1`, then with probability at least `1 − ε^{−1} η 2^{|A|+1}` over
`ψ ∼ E`, `ψ` satisfies temporal-thermal equivalence on `A` up to `ε` in trace distance:
`½‖tr_{Aᶜ}(ρ_d − g_β)‖₁ < ε`. -/
theorem lemma_S15 {S : Type*} [Fintype S] [DecidableEq S] (H : Op S)
    (u : Config S → Config S → ℂ) (E : Config S → ℝ) (hu : IsONEigenbasis H u E) (β : ℝ) (A : Finset S)
    (ν : Measure (S → QubitSphere)) [IsProbabilityMeasure ν]
    (hmom : ∀ x y, ∫ w, ketbra (prodVec w) x y ∂ν = gibbs β H x y)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η)
    (hETH : ∀ O : Op A, O.IsHermitian → opNorm O ≤ 1 →
      ∑ μ, (expect (u μ) (gibbs β H)).re *
        ((expect (u μ) (embedOp A O)).re - ((embedOp A O * gibbs β H).trace).re) ^ 2 ≤ η ^ 2) :
    1 - ε⁻¹ * η * (2 : ℝ) ^ (A.card + 1) ≤
      (ν {w | traceNorm (ptrace A (diagState u (prodVec w) - gibbs β H)) / 2 < ε}).toReal := by sorry

end SustainedComplexity

