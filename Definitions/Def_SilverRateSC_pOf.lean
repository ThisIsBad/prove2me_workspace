import Mathlib

namespace SilverRateSC

/-- **The exponent** `p(c) := log₂(1 + √(1 + c))`, (16). At `c = 1` it is the silver exponent
`p_sil = log₂(1 + √2)`.

Liu, Ye, *Silver Rate Is (Almost) Optimal for Gradient Descent: The Strongly Convex Case*,
arXiv:2609.26873, §4.1, (16), p. 17: "Define p = p(c) := log2(1 + √(1+c))."

**Formalization Note** `log₂` is `Real.logb 2`; it is used with `1 ≤ c ≤ 2`, where the argument
is positive. -/
noncomputable def pOf (c : ℝ) : ℝ := Real.logb 2 (1 + Real.sqrt (1 + c))

end SilverRateSC
