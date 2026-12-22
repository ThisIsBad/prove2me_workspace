import Mathlib
import Definitions.Def_ShadowTomography_UpperBound_tensorPow
import Definitions.Def_QubitPhaseEst_blochState
import Definitions.Def_QubitPhaseEst_IsSeed
import Definitions.Def_QubitPhaseEst_avgCost
import Definitions.Def_QubitPhaseEst_sgSeed

open scoped Matrix ComplexOrder

namespace QubitPhaseEst

/-- **Eqs. (17)–(20): the Susskind–Glogower seed.** arXiv:quant-ph/0411133v3, Sec. II, Eqs. (17)–(20),
p. 3. Compensating phases exist. For any such `γ`, the operator `ξ = Σ_{j,α}|e(j, α)⟩⟨e(j, α)|` is a seed
and achieves the bound (16).

**Formalization Note.** `IsCompensating` is the p. 3 prose, not the sign of the printed (18). -/
theorem eq_17_20 {N : ℕ} {r θ ψ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (b : SpinIdx N → Qb N → ℂ)
    (hb : IsStandardBasis b) :
    let R := ShadowTomography.UpperBound.tensorPow (blochState (blochVec r θ ψ)) N
    (∃ γ, IsCompensating b R γ) ∧
    ∀ γ, IsCompensating b R γ →
      IsSeed (sgSeed b γ) ∧
      avgCost Real.cos R (sgSeed b γ) =
        ∑ k, ∑ α, ∑ i, ‖braket (b (spinTop k α i)) R (b (spinBot k α i))‖ := by sorry

end QubitPhaseEst

