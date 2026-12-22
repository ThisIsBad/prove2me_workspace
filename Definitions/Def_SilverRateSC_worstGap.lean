import Mathlib
import Definitions.Def_SilverRateLB_gdRun
import Definitions.Def_HighResODE_NAGSC_FunctionClass

open scoped ENNReal

namespace SilverRateSC

/-- **Worst-case function-suboptimality ratio** `E_{n,κ}(H)`, (1):
`E_{n,κ}(H) := sup_{d ∈ ℕ} sup_{F ∈ F_{1/κ,1}(ℝ^d)} sup_{x_0 ≠ x_*} (F(x_n) − F(x_*)) / (F(x_0) − F(x_*))`,
with the class `F_{1/κ,1}(ℝ^d)`, the minimizer `x_*` and the iterate `x_n` as in `worstDist`.

Liu, Ye, *Silver Rate Is (Almost) Optimal for Gradient Descent: The Strongly Convex Case*,
arXiv:2609.26873, §1.1, (1), p. 5.

**Formalization Note** The supremum is taken in `ℝ≥0∞` (no junk `0` for an unbounded family).
The class is `HighResODE.NAGSC.IsS1 F κ⁻¹ 1`, the minimizer is the binder `x_*` with
`∀ y, F x_* ≤ F y`, and `x_n` is `SilverRateLB.gdRun F H x₀`. The denominator is positive for
`x_0 ≠ x_*` by strong convexity, and the numerator is nonnegative, so `ENNReal.ofReal` loses
nothing. -/
noncomputable def worstGap (κ : ℝ) (H : List ℝ) : ℝ≥0∞ :=
  ⨆ (d : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (_ : HighResODE.NAGSC.IsS1 F κ⁻¹ 1)
    (xs : EuclideanSpace ℝ (Fin d)) (_ : ∀ y, F xs ≤ F y)
    (x₀ : EuclideanSpace ℝ (Fin d)) (_ : x₀ ≠ xs),
    ENNReal.ofReal ((F (SilverRateLB.gdRun F H x₀) - F xs) / (F x₀ - F xs))

end SilverRateSC
