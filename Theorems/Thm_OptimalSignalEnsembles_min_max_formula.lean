import Mathlib
import Definitions.Def_pme_quantum_basics
import Definitions.Def_OptimalSignalEnsembles_IsChiOptimal
import Definitions.Def_OptimalSignalEnsembles_ensembleAverages

open ProjectiveMeasurementEquilibration

namespace OptimalSignalEnsembles

/-- **Min-max formula for χ\***, eq. (19). Let `A` be a set of density matrices on `ℂ^d` and
`(p, ρ)` a χ-optimal ensemble of `A`-states with average state `ρ*`. Then
1. `χ* = min_ρ max_{ρ₀ ∈ A} D(ρ₀‖ρ)`, the minimum over all average states `ρ` of ensembles of
   `A`-states;
2. the minimum is attained at `ρ*`, itself an average state of an ensemble of `A`-states;
3. the inner maximum at `ρ*` is attained: some `ρ₀ ∈ A` has `D(ρ₀‖ρ*) = χ*`;
4. `χ* = min_σ max_{ρ₀ ∈ A} D(ρ₀‖σ)` also with the minimum over all density matrices `σ`.

Schumacher–Westmoreland, *Optimal signal ensembles*, arXiv:quant-ph/9912122v1, Min-max formula for χ∗, eq. (19), p.9 (proof pp.9–10).

**Formalization Note.** `min`/`max` are `⨅`/`⨆` in `EReal`; their attainment is stated
separately (clauses 2 and 3). The χ-optimal ensemble is a hypothesis, as in the paper's
standing assumption of Sec. 5 (p.7); `exists_chiOptimal` provides one for every nonempty closed
`A`. -/
theorem min_max_formula {d : Type} [Fintype d] [DecidableEq d] (A : Set (Matrix d d ℂ))
    (hA : ∀ σ ∈ A, IsDensityMatrix σ) {n : ℕ} (p : Fin n → ℝ) (ρ : Fin n → Matrix d d ℂ)
    (hopt : IsChiOptimal A p ρ) :
    chiStar A = (⨅ σ ∈ ensembleAverages A, ⨆ ρ₀ ∈ A, relEntropy ρ₀ σ) ∧
      (avgState p ρ ∈ ensembleAverages A ∧
        (⨆ ρ₀ ∈ A, relEntropy ρ₀ (avgState p ρ)) = chiStar A) ∧
      (∃ ρ₀ ∈ A, relEntropy ρ₀ (avgState p ρ) = chiStar A) ∧
      chiStar A =
        (⨅ σ ∈ {σ : Matrix d d ℂ | IsDensityMatrix σ}, ⨆ ρ₀ ∈ A, relEntropy ρ₀ σ) := by sorry

end OptimalSignalEnsembles

