import Mathlib
import Definitions.Def_ConvBoundsQA_qPlus
import Definitions.Def_ConvBoundsQA_R

open MeasureTheory Filter Topology

namespace ConvBoundsQA

/-- Display (7): for `β ∈ (0, 1)` and every probability measure `μ` on `ℝ`,
`lim_{α↓0} R_{β,α}(μ) = q⁻_{1−β}(μ)` and `lim_{α↓0} R_{β−α,α}(μ) = q⁺_{1−β}(μ)`
(Blanchet, Lam, Liu, Wang, *Convolution Bounds on Quantile Aggregation*, arXiv:2007.09320v5, (7), p.7).

**Formalization Note** The limits are taken in `EReal` along `α → 0⁺` (`𝓝[>] 0`); for `β ∈ (0, 1)`
both limits are real numbers. -/
theorem eq_7 (μ : Measure ℝ) [IsProbabilityMeasure μ] (β : ℝ) (hβ : β ∈ Set.Ioo 0 1) :
    Tendsto (fun α => R β α μ) (𝓝[>] 0) (𝓝 (qMinus (1 - β) μ)) ∧
      Tendsto (fun α => R (β - α) α μ) (𝓝[>] 0) (𝓝 (qPlus (1 - β) μ)) := by sorry

end ConvBoundsQA

