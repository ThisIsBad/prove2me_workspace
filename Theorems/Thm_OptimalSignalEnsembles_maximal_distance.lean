import Mathlib
import Definitions.Def_pme_quantum_basics
import Definitions.Def_OptimalSignalEnsembles_IsChiOptimal

open ProjectiveMeasurementEquilibration

namespace OptimalSignalEnsembles

/-- **Maximal distance property**, eq. (17): let `A` be a set of density matrices and `(p, ρ)` a
χ-optimal ensemble of `A`-states with average state `ρ*`. Then `D(ρ₀‖ρ*) ≤ χ*` for every
`ρ₀ ∈ A`.

Schumacher–Westmoreland, *Optimal signal ensembles*, arXiv:quant-ph/9912122v1, Sec. 5, "Maximal distance property", eq. (17), p.8.

**Formalization Note.** The inequality is in `EReal`; since `χ*` is finite for an optimal
ensemble, it includes `D(ρ₀‖ρ*) < ⊤`, i.e. `supp ρ₀ ⊆ supp ρ*` (the proof's infinite case). -/
theorem maximal_distance {d : Type} [Fintype d] [DecidableEq d] (A : Set (Matrix d d ℂ))
    (hA : ∀ σ ∈ A, IsDensityMatrix σ) {n : ℕ} (p : Fin n → ℝ) (ρ : Fin n → Matrix d d ℂ)
    (hopt : IsChiOptimal A p ρ) :
    ∀ ρ₀ ∈ A, relEntropy ρ₀ (avgState p ρ) ≤ chiStar A := by sorry

end OptimalSignalEnsembles

