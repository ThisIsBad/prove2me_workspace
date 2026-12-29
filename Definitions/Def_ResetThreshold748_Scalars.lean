import Mathlib

namespace ResetThreshold748

/-! The scalar functions `W`, `p` and `S` (Sungbin Hong, *A uniform 7/48 cubic upper bound for reset thresholds*, hexagon:2611.00506v1, equations (1.3) and (1.4), p. 3). -/

/-- `W(x) = 1/16` for `x ≤ 1/4` and `W(x) = x(1/2 − x)` for `x ≥ 1/4` (equation (1.3), p. 3); the two
formulas agree at `x = 1/4`. -/
noncomputable def gapWeight (x : ℝ) : ℝ := if x ≤ 1 / 4 then 1 / 16 else x * (1 / 2 - x)

/-- The leading prefix cost `p(c, x) = min {c²(1/2 − x), 2(x − c)₊ W(x)}`, with `y₊ = max {y, 0}`
(equation (1.3), p. 3). -/
noncomputable def prefixCost (c x : ℝ) : ℝ :=
  min (c ^ 2 * (1 / 2 - x)) (2 * max (x - c) 0 * gapWeight x)

/-- The completion saving `S(c) = ∫_{1/2}^{(1+c)/2} (a²/2 − c²)₊ da` (equation (1.4), p. 3).

**Formalization Note.** The integrand is continuous, so the interval integral is the ordinary one. -/
noncomputable def completionSaving (c : ℝ) : ℝ :=
  ∫ a in (1 / 2 : ℝ)..((1 + c) / 2), max (a ^ 2 / 2 - c ^ 2) 0

end ResetThreshold748
