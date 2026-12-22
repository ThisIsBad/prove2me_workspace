import Mathlib
import Definitions.Def_ShadowTomography_UpperBound_tensorPow
import Definitions.Def_QubitPhaseEst_blochState
import Definitions.Def_QubitPhaseEst_IsSeed
import Definitions.Def_QubitPhaseEst_avgCost
import Definitions.Def_QubitPhaseEst_infidCost
import Definitions.Def_QubitPhaseEst_sgSeed
import Definitions.Def_QubitPhaseEst_optValue

open scoped Matrix ComplexOrder

namespace QubitPhaseEst

/-- **Optimal phase estimation for qubit mixed states.** D'Ariano, Macchiavello, Perinotti,
arXiv:quant-ph/0411133v3, Sec. II, Eqs. (16)–(21), p. 3, with the cost reduction (6)–(9), p. 2. For `N`
qubits, each in the state with Bloch vector `n` of length `r < 1` and polar angle `θ`:

1. every covariant seed has averaged cosine at most the value (21);
2. every Susskind–Glogower seed (19)–(20) with compensating phases is a seed and attains it;
3. a standard basis and compensating phases exist;
4. such a seed also minimizes the averaged periodicized variance and the averaged Uhlmann infidelity.

**Formalization Note.** Every Bloch direction is covered, through the azimuth `ψ`; the paper's case is
`ψ = 0`. Optimality is among covariant seeds (4), as in the paper; optimality among all POVMs is
Holevo's cited theorem. Clause 2 quantifies over every standard basis and every compensating `γ`. -/
theorem optimal_phase_estimation {N : ℕ} (hN : 1 ≤ N) {r θ ψ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let ρ := blochState (blochVec r θ ψ)
    let R := ShadowTomography.UpperBound.tensorPow ρ N
    (∀ ξ : Matrix (Qb N) (Qb N) ℂ, IsSeed ξ → avgCost Real.cos R ξ ≤ optValue N r θ) ∧
    (∀ (b : SpinIdx N → Qb N → ℂ) (γ : SpinIdx N → ℝ), IsStandardBasis b → IsCompensating b R γ →
      IsSeed (sgSeed b γ) ∧ avgCost Real.cos R (sgSeed b γ) = optValue N r θ) ∧
    (∃ (b : SpinIdx N → Qb N → ℂ) (γ : SpinIdx N → ℝ), IsStandardBasis b ∧ IsCompensating b R γ) ∧
    (∀ (b : SpinIdx N → Qb N → ℂ) (γ : SpinIdx N → ℝ), IsStandardBasis b → IsCompensating b R γ →
      ∀ ξ : Matrix (Qb N) (Qb N) ℂ, IsSeed ξ →
        avgCost vCost R (sgSeed b γ) ≤ avgCost vCost R ξ ∧
        avgCost (infidCost ρ) R (sgSeed b γ) ≤ avgCost (infidCost ρ) R ξ) := by sorry

end QubitPhaseEst

