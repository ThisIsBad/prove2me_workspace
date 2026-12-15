import Mathlib
import Definitions.Def_BBPSSW_Distill_pauli

namespace QubitPhaseEst

/-- **The one-qubit state with Bloch vector `n`.** D'Ariano, Macchiavello, Perinotti, *Optimal
phase estimation for qubit mixed states*, arXiv:quant-ph/0411133v3, Sec. II, unnumbered, p. 1:
`ρ_n = ½(I + n·σ)`.

**Formalization Note.** The Pauli matrices are the published `BBPSSW.Distill.pauli`, on `Fin 2`
with `0` = spin up, so `σ_z = diag(1, −1)`. The bound `|n| < 1` of the paper is a hypothesis of the
theorems, not part of this definition; it is written `n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 < 1`, because
the default norm on `Fin 3 → ℝ` is the sup norm. -/
noncomputable def blochState (n : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + (n 0 : ℂ) • BBPSSW.Distill.pauli .x + (n 1 : ℂ) • BBPSSW.Distill.pauli .y
    + (n 2 : ℂ) • BBPSSW.Distill.pauli .z)

/-- The Bloch vector `r (sin θ cos ψ, sin θ sin ψ, cos θ)` of length `r` (for `0 ≤ r`).
arXiv:quant-ph/0411133v3, Sec. II, p. 3: the paper's angle `θ`, with `ψ = 0` there, since it takes
`n` without `y` component (p. 2).

**Formalization Note.** The azimuth `ψ` is the generalization of this formalization: every Bloch
vector is of this form. -/
noncomputable def blochVec (r θ ψ : ℝ) : Fin 3 → ℝ :=
  ![r * Real.sin θ * Real.cos ψ, r * Real.sin θ * Real.sin ψ, r * Real.cos θ]

end QubitPhaseEst
