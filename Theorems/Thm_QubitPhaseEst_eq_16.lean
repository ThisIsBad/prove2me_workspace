import Mathlib
import Definitions.Def_ShadowTomography_UpperBound_tensorPow
import Definitions.Def_QubitPhaseEst_blochState
import Definitions.Def_QubitPhaseEst_IsSeed
import Definitions.Def_QubitPhaseEst_avgCost
import Definitions.Def_QubitPhaseEst_IsStandardBasis

open scoped Matrix ComplexOrder

namespace QubitPhaseEst

/-- **Eq. (16).** arXiv:quant-ph/0411133v3, Sec. II, Eq. (16), p. 3: for every seed `ξ`,
`⟨c⟩ ≤ |Σ_{m,jα} ⟨m, jα|ξ|m+1, jα⟩⟨m+1, jα|R_n|m, jα⟩| ≤ Σ_{m,jα} |⟨m, jα|ξ|m+1, jα⟩⟨m+1, jα|R_n|m, jα⟩|
≤ Σ_{m,jα} |⟨m+1, jα|R_n|m, jα⟩|`, the last bound following from positivity of `ξ`.

**Formalization Note.** The three inequalities of the printed chain are the three conjuncts.
`(k, α, i)` runs over the adjacent pairs of the standard basis `b`: `spinTop k α i` is `|m+1, jα⟩` and
`spinBot k α i` is `|m, jα⟩`. The Bloch vector is `r (sin θ cos ψ, sin θ sin ψ, cos θ)`; the paper's case
is `ψ = 0`. -/
theorem eq_16 {N : ℕ} {r θ ψ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (b : SpinIdx N → Qb N → ℂ)
    (hb : IsStandardBasis b) (ξ : Matrix (Qb N) (Qb N) ℂ) (hξ : IsSeed ξ) :
    let R := ShadowTomography.UpperBound.tensorPow (blochState (blochVec r θ ψ)) N
    avgCost Real.cos R ξ ≤
        ‖∑ k, ∑ α, ∑ i, braket (b (spinBot k α i)) ξ (b (spinTop k α i)) *
          braket (b (spinTop k α i)) R (b (spinBot k α i))‖ ∧
      ‖∑ k, ∑ α, ∑ i, braket (b (spinBot k α i)) ξ (b (spinTop k α i)) *
          braket (b (spinTop k α i)) R (b (spinBot k α i))‖ ≤
        ∑ k, ∑ α, ∑ i, ‖braket (b (spinBot k α i)) ξ (b (spinTop k α i)) *
          braket (b (spinTop k α i)) R (b (spinBot k α i))‖ ∧
      ∑ k, ∑ α, ∑ i, ‖braket (b (spinBot k α i)) ξ (b (spinTop k α i)) *
          braket (b (spinTop k α i)) R (b (spinBot k α i))‖ ≤
        ∑ k, ∑ α, ∑ i, ‖braket (b (spinTop k α i)) R (b (spinBot k α i))‖ := by sorry

end QubitPhaseEst

