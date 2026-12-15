import Mathlib
import Definitions.Def_ConvBoundsQA_R

open MeasureTheory

namespace ConvBoundsQA

/-- The monotonicity used in (10): for `0 ⩽ t < t + s ⩽ 1` and `β₀ ∈ [s, t + s]`,
`R_{t,s}(μ) ⩽ R_{t+s−β₀,β₀}(μ)` for every probability measure `μ` on `ℝ`
(Blanchet, Lam, Liu, Wang, *Convolution Bounds on Quantile Aggregation*, arXiv:2007.09320v5, §4, p.8:
"noting that `R_{t,s} ⩽ R_{t+s−β₀,β₀}`").

**Formalization Note** The page compares the averages of the quantile over `[1 − t − s, 1 − t]` and
over `[1 − t − s, 1 − t − s + β₀]`. Values lie in `EReal`. `R` is total in Lean: when `R_{0,1}(μ)` (the
mean) is undefined its value is `−∞`, and the inequality is stated for that value as well. -/
theorem rvar_monotone (μ : Measure ℝ) [IsProbabilityMeasure μ] (t s β₀ : ℝ) (ht : 0 ≤ t)
    (hts : t < t + s) (hts1 : t + s ≤ 1) (hβ₀ : β₀ ∈ Set.Icc s (t + s)) :
    R t s μ ≤ R (t + s - β₀) β₀ μ := by sorry

end ConvBoundsQA

