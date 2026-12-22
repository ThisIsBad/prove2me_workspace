import Mathlib
import Definitions.Def_ShadowTomography_UpperBound_tensorPow
import Definitions.Def_QubitPhaseEst_blochState
import Definitions.Def_QubitPhaseEst_IsStandardBasis
import Definitions.Def_QubitPhaseEst_optValue

open scoped Matrix ComplexOrder

namespace QubitPhaseEst

/-- **The block-diagonal form of `R_n`, Eqs. (11)–(14).** arXiv:quant-ph/0411133v3, Sec. II,
Eqs. (11)–(14), p. 2. A standard angular-momentum basis of `N` qubits exists, with the multiplicities
`d_j` of (14). In any such basis `R_n = ρ_n^{⊗N}` is block diagonal in `(j, α)`, and its block is
`(r₊r₋)^J T diag((r₊/r₋)^m) T†`, with `T = e^{−iψJ_z} e^{−iθJ_y}` in the spin-`j` representation.

**Formalization Note.** The paper writes the decomposition in the basis rotated to `b = n/r`. Here it
is in the `z` basis `|m, jα⟩ = |j, m, α⟩_z`, through `|j, m, α⟩_b = T|j, m, α⟩_z` (pp. 2–3), and this form
also covers `r = 0`, where `b` is undefined. The factor `T` carries the general Bloch direction; the
paper's "`e^{iθJ_y}` for some `θ`" is `θ ↦ −θ` at `ψ = 0`. -/
theorem eq_11_14 (N : ℕ) :
    (∃ b : SpinIdx N → Qb N → ℂ, IsStandardBasis b) ∧
    ∀ r θ ψ : ℝ, 0 ≤ r → r < 1 → ∀ b : SpinIdx N → Qb N → ℂ, IsStandardBasis b →
      let R := ShadowTomography.UpperBound.tensorPow (blochState (blochVec r θ ψ)) N
      (∀ (k : Fin (N / 2 + 1)) (α : Fin (mult N k)) (i' i : Fin (N - 2 * (k : ℕ) + 1)),
        let T := spinRotZ (N - 2 * (k : ℕ)) ψ * spinRotY (N - 2 * (k : ℕ)) (-θ)
        braket (b ⟨k, (i', α)⟩) R (b ⟨k, (i, α)⟩) =
          (((rPlus r * rMinus r) ^ ((N : ℝ) / 2) : ℝ) : ℂ) *
            (T * Matrix.diagonal (fun l : Fin (N - 2 * (k : ℕ) + 1) =>
              (((rPlus r / rMinus r) ^ spinM (N - 2 * (k : ℕ)) l : ℝ) : ℂ)) * Tᴴ) i' i) ∧
      (∀ s' s : SpinIdx N, ¬ (s'.1 = s.1 ∧ (s'.2.2 : ℕ) = (s.2.2 : ℕ)) →
        braket (b s') R (b s) = 0) := by sorry

end QubitPhaseEst

