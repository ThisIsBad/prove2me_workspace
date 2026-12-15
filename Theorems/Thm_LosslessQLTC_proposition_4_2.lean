import Mathlib
import Definitions.Def_LosslessQLTC_Heavy

namespace LosslessQLTC

/-- Proposition 4.2 (arXiv:2610.00525, held version, sha256 d61f0ed9…, p.30):
`∥δH_r∥ ≥ Σ_{t ∈ Ter} ∥δH_r(t)∥ − (k − r) ∥E_r∥ − 2 ∥E_{r+1}∥` (4.7). -/
theorem proposition_4_2 {k r : ℕ} (X : SquareComplex k) (hr : r < k) (f : Level X r → ZMod 2)
    (γ : ℕ → ℝ) (hγ : IsThresholds k r γ) :
    (∑ t ∈ terminals X f γ, normC X (delta X r (clusterCochain X f γ t))) -
        ((k : ℝ) - r) * excessNorm X f γ r - 2 * excessNorm X f γ (r + 1) ≤
      normC X (delta X r f) := by sorry

end LosslessQLTC

