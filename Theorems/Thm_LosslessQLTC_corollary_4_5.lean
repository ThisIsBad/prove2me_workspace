import Mathlib
import Definitions.Def_LosslessQLTC_Heavy

namespace LosslessQLTC

/-- Corollary 4.5 (arXiv:2610.00525, held version, sha256 d61f0ed9…, p.33): for every
`0 ≤ i ≤ r + 1`, `∥E_i∥ ≤ Σ_{j=1}^i ((k − j)! / (k − i)!) (∥Same_j∥ + ∥Light_j∥)` (4.16).

**Formalization Note.** `j ≤ i ≤ r + 1 ≤ k`, so both natural-number subtractions are true ones. -/
theorem corollary_4_5 {k r : ℕ} (X : SquareComplex k) (hr : r < k) (f : Level X r → ZMod 2)
    (γ : ℕ → ℝ) (hγ : IsThresholds k r γ) (i : ℕ) (hi : i ≤ r + 1) :
    excessNorm X f γ i ≤
      ∑ j ∈ Finset.Icc 1 i, (((k - j).factorial : ℝ) / ((k - i).factorial : ℝ)) *
        (sameNorm X f γ j + lightNorm X f γ j) := by sorry

end LosslessQLTC

