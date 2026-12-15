import Mathlib
import Definitions.Def_LRClustering_Main_GaussCauchy

set_option autoImplicit false
open scoped Topology

namespace LRClustering.Main

/-- Lemma 1, arXiv:math-ph/0506030v3, p. 9, Eq. (50) (corrected uniformity clause). For `E ∈ ℝ`,
`α > 0`: (i) for every `z` with `Im z > 0` the truncated integral converges to the right-hand
side of (50) as `T → ∞`; (ii) the convergence is uniform on every strip
`{z : Im z > 0, |Re z| ≤ R}`; (iii) it is uniform on every half-plane `{z : Im z ≥ ε}`, `ε > 0`.
(The paper's "uniform in `z ∈ ℂ₊`" is false: see the item's description.) -/
theorem lemma_1 (E α : ℝ) (hα : 0 < α) :
    (∀ z : ℂ, 0 < z.im →
      Filter.Tendsto (fun T : ℝ => gaussCauchyTrunc E α T z) Filter.atTop
        (𝓝 (gaussCauchyLimit E α z))) ∧
    (∀ R : ℝ, 0 < R →
      TendstoUniformlyOn (fun T : ℝ => fun z : ℂ => gaussCauchyTrunc E α T z)
        (gaussCauchyLimit E α) Filter.atTop {z : ℂ | 0 < z.im ∧ |z.re| ≤ R}) ∧
    (∀ ε : ℝ, 0 < ε →
      TendstoUniformlyOn (fun T : ℝ => fun z : ℂ => gaussCauchyTrunc E α T z)
        (gaussCauchyLimit E α) Filter.atTop {z : ℂ | ε ≤ z.im}) := by sorry

end LRClustering.Main

