import Mathlib
import Definitions.Def_ShadowTomography_UpperBound_tensorPow
import Definitions.Def_QubitPhaseEst_blochState
import Definitions.Def_QubitPhaseEst_IsSeed
import Definitions.Def_QubitPhaseEst_avgCost
import Definitions.Def_QubitPhaseEst_infidCost

open scoped Matrix ComplexOrder

namespace QubitPhaseEst

/-- **Both costs depend on `φ` only through its cosine.** arXiv:quant-ph/0411133v3, Sec. II, p. 2,
before Eq. (9): for an admissible seed, the averaged periodicized variance is `2(1 − ⟨c⟩)` and the
averaged infidelity is `((n_x² + n_y²)/2)(1 − ⟨c⟩)`, where `⟨c⟩ = avgCost Real.cos R ξ` is the
averaged cosine of Eq. (9). So maximizing `⟨c⟩` minimizes both.

**Formalization Note.** The infidelity coefficient is that of the corrected Eq. (8) (see
`QubitPhaseEst.eq_8`). -/
theorem costs_through_cosine {N : ℕ} (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 < 1)
    (ξ : Matrix (Qb N) (Qb N) ℂ) (hξ : IsSeed ξ) :
    avgCost vCost (ShadowTomography.UpperBound.tensorPow (blochState n) N) ξ =
        2 * (1 - avgCost Real.cos (ShadowTomography.UpperBound.tensorPow (blochState n) N) ξ) ∧
      avgCost (infidCost (blochState n)) (ShadowTomography.UpperBound.tensorPow (blochState n) N) ξ =
        (n 0 ^ 2 + n 1 ^ 2) / 2 * (1 - avgCost Real.cos (ShadowTomography.UpperBound.tensorPow (blochState n) N) ξ) := by sorry

end QubitPhaseEst

