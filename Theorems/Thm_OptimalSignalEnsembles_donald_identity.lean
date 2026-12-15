import Mathlib
import Definitions.Def_pme_quantum_basics
import Definitions.Def_OptimalSignalEnsembles_IsEnsemble
import Definitions.Def_OptimalSignalEnsembles_holevoChi

open ProjectiveMeasurementEquilibration

namespace OptimalSignalEnsembles

/-- **Donald's identity**, eq. (8): for every finite ensemble `(p, ρ)` of density matrices with
average state `ρ̄` and every density matrix `σ`,
`∑ₖ pₖ D(ρₖ‖σ) = χ + D(ρ̄‖σ)`.

Schumacher–Westmoreland, *Optimal signal ensembles*, arXiv:quant-ph/9912122v1, eq. (8), p.5.

**Formalization Note.** Both sides are in `EReal` and may equal `⊤` (when some member of positive
weight is not supported in `supp σ`); `0 * ⊤ = 0` for members of zero weight. -/
theorem donald_identity {d : Type} [Fintype d] [DecidableEq d] {n : ℕ}
    (p : Fin n → ℝ) (ρ : Fin n → Matrix d d ℂ) (hens : IsEnsemble {σ | IsDensityMatrix σ} p ρ)
    (σ : Matrix d d ℂ) (hσ : IsDensityMatrix σ) :
    ∑ k, (p k : EReal) * relEntropy (ρ k) σ =
      (holevoChi p ρ : EReal) + relEntropy (avgState p ρ) σ := by sorry

end OptimalSignalEnsembles

