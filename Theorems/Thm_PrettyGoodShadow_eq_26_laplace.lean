import Mathlib
import Definitions.Def_PrettyGoodShadow_laplaceRisk

open MeasureTheory

namespace PrettyGoodShadow

/-- **Eq. (26), the Laplace estimator** ([MG22, Proposition 4], cited in arXiv:2610.06781, sha256 bd055b7d…, p.27).
After `m` samples `z_1, …, z_m ∼ Ber(θ)`, the Laplace estimator `θ̂_m = (z_1 + … + z_m + 1)/(m + 2)` satisfies
`E[D(Ber(θ) ∥ Ber(θ̂_m))] ≤ log((m + 2)/(m + 1))`, both for fixed `θ` and, by averaging, for random `θ`.

**Formalization Note** Random `θ` is a probability measure `μ` on `ℝ` carried by `[0, 1]`. Integrability of the
risk is part of the statement, so the second clause cannot come from a junk integral. `m = 0` is included, as on
the page. -/
theorem eq_26_laplace (m : ℕ) :
    (∀ θ ∈ Set.Icc (0 : ℝ) 1, laplaceRisk m θ ≤ Real.log (((m : ℝ) + 2) / ((m : ℝ) + 1))) ∧
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], (∀ᵐ θ ∂μ, θ ∈ Set.Icc (0 : ℝ) 1) →
      Integrable (laplaceRisk m) μ ∧
        ∫ θ, laplaceRisk m θ ∂μ ≤ Real.log (((m : ℝ) + 2) / ((m : ℝ) + 1))) := by sorry

end PrettyGoodShadow

