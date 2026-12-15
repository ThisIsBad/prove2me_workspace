import Mathlib
import Definitions.Def_pme_quantum_basics
import Definitions.Def_OptimalSignalEnsembles_IsEnsemble
import Definitions.Def_OptimalSignalEnsembles_holevoChi

open ProjectiveMeasurementEquilibration

namespace OptimalSignalEnsembles

/-- **χ as an average relative entropy**, eq. (4): for every finite ensemble `(p, ρ)` of
density matrices with average state `ρ̄`, `χ = ∑ₖ pₖ D(ρₖ‖ρ̄)`.

Schumacher–Westmoreland, *Optimal signal ensembles*, arXiv:quant-ph/9912122v1, eq. (4), p.3.

**Formalization Note.** `D` is the published `relEntropy`, valued in `EReal` and `⊤` unless
`supp ρₖ ⊆ supp ρ̄`. A member with `pₖ = 0` may have `D(ρₖ‖ρ̄) = ⊤`; `EReal` has `0 * ⊤ = 0`,
so such a member contributes nothing, as on the page. -/
theorem chi_eq_sum_relEntropy {d : Type} [Fintype d] [DecidableEq d] {n : ℕ}
    (p : Fin n → ℝ) (ρ : Fin n → Matrix d d ℂ) (hens : IsEnsemble {σ | IsDensityMatrix σ} p ρ) :
    (holevoChi p ρ : EReal) = ∑ k, (p k : EReal) * relEntropy (ρ k) (avgState p ρ) := by sorry

end OptimalSignalEnsembles

