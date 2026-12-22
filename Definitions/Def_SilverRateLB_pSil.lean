import Mathlib

namespace SilverRateLB

/-- **The silver exponent** `p_sil := log₂(1 + √2) ≈ 1.2716`, the base-2 logarithm of the
silver ratio `1 + √2`.

Ye, Liu, *Silver Rate Is (Almost) Optimal for Gradient Descent*, arXiv:2609.09152, §1, p. 3:
"psil := log2(1 + √2) ≈ 1.2716".

**Formalization Note** `log₂` is `Real.logb 2`. -/
noncomputable def pSil : ℝ := Real.logb 2 (1 + Real.sqrt 2)

end SilverRateLB
