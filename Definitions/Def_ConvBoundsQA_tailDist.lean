import Mathlib

open MeasureTheory ProbabilityTheory

namespace ConvBoundsQA

/-- The distribution function of the `t`-tail distribution:
`x ↦ max {(μ(−∞, x] − t)/(1 − t), 0}` (Blanchet, Lam, Liu, Wang, arXiv:2007.09320v5, §4, p.10).

**Formalization Note** It is written `max (F(x) − t) 0 / max (1 − t) 0` with `F = cdf μ`, which is
the page's formula for `t < 1` (the only range used) and makes the function monotone for every `t`.
For a probability measure `cdf μ x = μ(−∞, x]`. -/
noncomputable def tailCdf (μ : Measure ℝ) (t : ℝ) : StieltjesFunction ℝ where
  toFun x := max (cdf μ x - t) 0 / max (1 - t) 0
  mono' := by
    intro x y hxy
    exact div_le_div_of_nonneg_right
      (max_le_max (sub_le_sub_right ((cdf μ).mono hxy) t) le_rfl) (le_max_right _ _)
  right_continuous' := by
    intro x
    have hφ : Continuous (fun y : ℝ => max (y - t) 0 / max (1 - t) 0) := by fun_prop
    exact hφ.continuousAt.comp_continuousWithinAt ((cdf μ).right_continuous x)

/-- The `t`-tail distribution `μ^{t+}` of `μ`, for `t ∈ [0, 1)`: the probability measure with
`μ^{t+}(−∞, x] = max {(μ(−∞, x] − t)/(1 − t), 0}`, the law of `q_U(μ)` with `U` uniform on `[t, 1]`
(Blanchet, Lam, Liu, Wang, arXiv:2007.09320v5, §4, p.10). "`μ` admits a decreasing density beyond
its `t`-quantile" means that `μ^{t+}` admits a decreasing density (p.10).

**Formalization Note** It is the Stieltjes measure of `tailCdf μ t`, i.e. the unique measure with that
distribution function. -/
noncomputable def tailDist (μ : Measure ℝ) (t : ℝ) : Measure ℝ :=
  (tailCdf μ t).measure

end ConvBoundsQA
