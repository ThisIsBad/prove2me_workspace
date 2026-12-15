import Mathlib
import Definitions.Def_LosslessQLTC_Heavy

namespace LosslessQLTC

/-- Theorem 4.4 (arXiv:2610.00525, held version, sha256 d61f0ed9…, p.32): for every
`1 ≤ i ≤ r + 1`, `∥E_i∥ ≤ (k − i + 1) ∥E_{i−1}∥ + ∥Same_i∥ + ∥Light_i∥` (4.15). -/
theorem theorem_4_4 {k r : ℕ} (X : SquareComplex k) (hr : r < k) (f : Level X r → ZMod 2)
    (γ : ℕ → ℝ) (hγ : IsThresholds k r γ) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ r + 1) :
    excessNorm X f γ i ≤
      ((k : ℝ) - i + 1) * excessNorm X f γ (i - 1) + sameNorm X f γ i + lightNorm X f γ i := by sorry

end LosslessQLTC

