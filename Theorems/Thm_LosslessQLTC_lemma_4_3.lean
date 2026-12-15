import Mathlib
import Definitions.Def_LosslessQLTC_Heavy

namespace LosslessQLTC

/-- Lemma 4.3 (arXiv:2610.00525, held version, sha256 d61f0ed9…, p.31): for every heavy vertex `a`,
`E(a) ≤ Same(a) + Light(a) + Σ_{x ∈ Ch(a)} E(x)` (4.12). -/
theorem lemma_4_3 {k r : ℕ} (X : SquareComplex k) (hr : r < k) (f : Level X r → ZMod 2)
    (γ : ℕ → ℝ) (hγ : IsThresholds k r γ) (a : X.Vtx) (ha : a ∈ heavy X f γ) :
    excess X f γ a ≤ same X f γ a + light X f γ a + ∑ x ∈ Ch X f γ a, excess X f γ x := by sorry

end LosslessQLTC

