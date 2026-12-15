import Mathlib
import Definitions.Def_pme_quantum_basics
import Definitions.Def_OptimalSignalEnsembles_IsEnsemble
import Definitions.Def_OptimalSignalEnsembles_holevoChi

open ProjectiveMeasurementEquilibration

namespace OptimalSignalEnsembles

/-- Eq. (9): for every finite ensemble `(p, ρ)` of density matrices with average state `ρ̄` and
every density matrix `σ`, `∑ₖ pₖ D(ρₖ‖σ) ≥ χ`, with equality if and only if `σ = ρ̄`.

Schumacher–Westmoreland, *Optimal signal ensembles*, arXiv:quant-ph/9912122v1, Sec. 4, first bullet, eq. (9), p.5.

**Formalization Note.** The comparison is in `EReal` (the left side may be `⊤`). -/
theorem chi_le_sum_relEntropy {d : Type} [Fintype d] [DecidableEq d] {n : ℕ}
    (p : Fin n → ℝ) (ρ : Fin n → Matrix d d ℂ) (hens : IsEnsemble {σ | IsDensityMatrix σ} p ρ)
    (σ : Matrix d d ℂ) (hσ : IsDensityMatrix σ) :
    (holevoChi p ρ : EReal) ≤ ∑ k, (p k : EReal) * relEntropy (ρ k) σ ∧
      ((holevoChi p ρ : EReal) = ∑ k, (p k : EReal) * relEntropy (ρ k) σ ↔
        σ = avgState p ρ) := by sorry

end OptimalSignalEnsembles

