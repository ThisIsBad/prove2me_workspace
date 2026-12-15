import Mathlib
import Definitions.Def_ConvBoundsQA_qPlus
import Definitions.Def_ConvBoundsQA_R
import Definitions.Def_ConvBoundsQA_tailDist

open MeasureTheory

namespace ConvBoundsQA

/-- Display (13): for a probability measure `μ` on `ℝ` and `t ∈ [0, 1)`,
`R_{β,α}(μ^{t+}) = R_{(1−t)β,(1−t)α}(μ)` for all `0 ⩽ β < β + α ⩽ 1`, and
`q⁻_u(μ^{t+}) = q⁻_{t+(1−t)u}(μ)` for all `u ∈ (0, 1]`
(Blanchet, Lam, Liu, Wang, *Convolution Bounds on Quantile Aggregation*, arXiv:2007.09320v5, (13), p.10).

**Formalization Note** `μ^{t+}` is `tailDist μ t`. `R` is total in Lean: at `(β, α) = (0, 1)` and
`t = 0` both sides are `R_{0,1}(μ)` (the mean, undefined outside `M₁`, where it takes the value `−∞`),
and the identity is stated for that value as well. -/
theorem eq_13 (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∀ β α : ℝ, 0 ≤ β → β < β + α → β + α ≤ 1 →
        R β α (tailDist μ t) = R ((1 - t) * β) ((1 - t) * α) μ) ∧
      (∀ u ∈ Set.Ioc (0 : ℝ) 1, qMinus u (tailDist μ t) = qMinus (t + (1 - t) * u) μ) := by sorry

end ConvBoundsQA

