import Mathlib
import Definitions.Def_ShadowTomography_UpperBound_tensorPow
import Definitions.Def_QubitPhaseEst_blochState
import Definitions.Def_QubitPhaseEst_IsStandardBasis
import Definitions.Def_QubitPhaseEst_optValue

open scoped Matrix ComplexOrder

namespace QubitPhaseEst

/-- **Eq. (21), second equality chain.** arXiv:quant-ph/0411133v3, Sec. II, Eq. (21), p. 3:
`Σ_{m,j,α} |⟨m+1, jα|R_n|m, jα⟩|` equals the explicit sum over `j` and `m` with the rotation
`T = e^{iθJ_y}`; it depends on the Bloch vector only through `r` and `θ`.

**Formalization Note.** `optValue` keeps the paper's `e^{iθJ_y}`. The block of `R_n` carries
`e^{−iψJ_z} e^{−iθJ_y}` (`QubitPhaseEst.eq_11_14`); neither the sign of `θ` nor `ψ` changes the moduli. -/
theorem eq_21 {N : ℕ} {r θ ψ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (b : SpinIdx N → Qb N → ℂ)
    (hb : IsStandardBasis b) :
    let R := ShadowTomography.UpperBound.tensorPow (blochState (blochVec r θ ψ)) N
    ∑ k, ∑ α, ∑ i, ‖braket (b (spinTop k α i)) R (b (spinBot k α i))‖ = optValue N r θ := by sorry

end QubitPhaseEst

