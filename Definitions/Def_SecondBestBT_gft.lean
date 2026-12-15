import Mathlib

open MeasureTheory

namespace SecondBestBT

/-- The expected gains from trade of an allocation rule,
`GFT_{F_S,F_B}(x) = ∫ (b − s) x(s, b) dF_S(s) dF_B(b)` (Liu–Qin–Ren–Wang, arXiv:2606.03849, held
version sha256 17184930…, Section 2, p.4).

**Formalization Note** `p = (s, b)`, seller first; the product measure encodes independence.
For mechanisms, integrability of the integrand is part of `WellDefined`. -/
noncomputable def gft (μS μB : Measure ℝ) (x : ℝ × ℝ → ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, (p.2 - p.1) * x p ∂(μS.prod μB)

end SecondBestBT
