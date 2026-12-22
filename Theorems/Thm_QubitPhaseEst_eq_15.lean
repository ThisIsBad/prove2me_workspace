import Mathlib
import Definitions.Def_ShadowTomography_UpperBound_tensorPow
import Definitions.Def_QubitPhaseEst_blochState
import Definitions.Def_QubitPhaseEst_avgCost
import Definitions.Def_QubitPhaseEst_IsStandardBasis

open scoped Matrix ComplexOrder

namespace QubitPhaseEst

/-- **Eq. (15).** arXiv:quant-ph/0411133v3, Sec. II, Eq. (15), p. 2: in a standard basis only the terms
with the same `(j, α)` survive in (10):
`⟨c⟩ = Re Σ_{m,jα} ⟨m, jα|ξ|m+1, jα⟩⟨m+1, jα|R_n|m, jα⟩`.

**Formalization Note.** `(k, α, i)` runs over the adjacent pairs: `spinTop k α i` is `|m+1, jα⟩` and
`spinBot k α i` is `|m, jα⟩`. The hypothesis on `ξ` holds for every seed; without it `Tr[…]` is not real
and the two exponentials of (9) do not combine. -/
theorem eq_15 {N : ℕ} {r θ ψ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (b : SpinIdx N → Qb N → ℂ)
    (hb : IsStandardBasis b) (ξ : Matrix (Qb N) (Qb N) ℂ) (hξ : ξ.IsHermitian) :
    let R := ShadowTomography.UpperBound.tensorPow (blochState (blochVec r θ ψ)) N
    avgCost Real.cos R ξ =
      (∑ k, ∑ α, ∑ i, braket (b (spinBot k α i)) ξ (b (spinTop k α i)) *
        braket (b (spinTop k α i)) R (b (spinBot k α i))).re := by sorry

end QubitPhaseEst

