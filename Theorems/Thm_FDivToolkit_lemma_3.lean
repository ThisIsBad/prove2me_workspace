import Definitions.Def_FDivToolkit_IsAdmissibleH
import Definitions.Def_FDivToolkit_weibullH

open Filter

namespace FDivToolkit

/-- Lemma 3, Kruse, Schneider & Schweizer, SSRN 3680475 (Aug 25, 2020), p.13: the Weibull `H` of (10)
is strictly increasing with `lim_{y→∞} H(y) = ∞`, `H(0) = 0` and `L = lim_{y→−∞} H(y) = −∞`; it is
convex and continuously differentiable with `H′(0) = 1`; and it is increasing in `θ`.

**Formalization Note.** `IsAdmissibleH` carries monotonicity, the limit at `+∞`, `H(0) = 0` and
continuity. "Increasing in `θ`" is pointwise and weak, as `H` does not depend on `θ` on `y < 0`. -/
theorem lemma_3 {k θ : ℝ} (hk : 0 < k) (hθ : max k 1 < θ) :
    IsAdmissibleH (weibullH k θ) ∧
    Tendsto (weibullH k θ) atBot atBot ∧
    ConvexOn ℝ Set.univ (weibullH k θ) ∧
    ContDiff ℝ 1 (weibullH k θ) ∧
    deriv (weibullH k θ) 0 = 1 ∧
    ∀ θ' : ℝ, θ ≤ θ' → ∀ y : ℝ, weibullH k θ y ≤ weibullH k θ' y := by sorry

end FDivToolkit

