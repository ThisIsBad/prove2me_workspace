import Mathlib
import Definitions.Def_pme_quantum_basics
import Definitions.Def_OptimalSignalEnsembles_IsChiOptimal

open ProjectiveMeasurementEquilibration

namespace OptimalSignalEnsembles

/-- **Equal distance property**, eq. (18): let `A` be a set of density matrices and `(p, ρ)` a
χ-optimal ensemble of `A`-states with average state `ρ*`. Every member `ρₖ` with `pₖ ≠ 0`
satisfies `D(ρₖ‖ρ*) = χ*`.

Schumacher–Westmoreland, *Optimal signal ensembles*, arXiv:quant-ph/9912122v1, Sec. 5, "Equal distance property", eq. (18), p.9.

**Formalization Note.** The equality is in `EReal`. -/
theorem equal_distance {d : Type} [Fintype d] [DecidableEq d] (A : Set (Matrix d d ℂ))
    (hA : ∀ σ ∈ A, IsDensityMatrix σ) {n : ℕ} (p : Fin n → ℝ) (ρ : Fin n → Matrix d d ℂ)
    (hopt : IsChiOptimal A p ρ) (k : Fin n) (hk : p k ≠ 0) :
    relEntropy (ρ k) (avgState p ρ) = chiStar A := by sorry

end OptimalSignalEnsembles

