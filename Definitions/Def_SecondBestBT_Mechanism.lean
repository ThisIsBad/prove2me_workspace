import Mathlib

namespace SecondBestBT

/-- A direct mechanism for bilateral trade (Liu–Qin–Ren–Wang, arXiv:2606.03849, held version
sha256 17184930…, Section 2, p.4): an allocation rule `x`, the probability of trade at the
reported profile, the buyer's expected payment `pB` and the seller's expected revenue `pS`.

**Formalization Note** Every rule is a function of the reported profile `(s, b) : ℝ × ℝ` with the
**seller's report first**, as in the paper's `x(s, b)`. Payments are signed reals ("we allow
signed transfers", p.1). Values outside the type set are irrelevant to every notion of the
mission; the constraint `x ∈ [0, 1]` on the type set is part of `WellDefined`. -/
structure Mechanism where
  /-- allocation rule `x(s, b)`: probability of trade at reports `(s, b)` -/
  x : ℝ × ℝ → ℝ
  /-- buyer's expected payment `p_B(s, b)` -/
  pB : ℝ × ℝ → ℝ
  /-- seller's expected revenue `p_S(s, b)` -/
  pS : ℝ × ℝ → ℝ

end SecondBestBT
