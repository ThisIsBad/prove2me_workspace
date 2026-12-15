import Mathlib
import Definitions.Def_LowRankMisspec_RankOne_Laws
import Definitions.Def_LowRankMisspec_RankOne_Divergences

namespace LowRankMisspec.RankOne

/-- §A.2, Eq. (5): for rows `p_t, r_t ∈ Δ([σ])`,
`‖⊗_t p_t − ⊗_t r_t‖₁ ≤ √(2 Σ_t χ²(p_t ‖ r_t))`, in `ℝ≥0∞` (the right side is `+∞` when some
`p_t` is not supported on the support of `r_t`). -/
theorem eq_5 {σ T : ℕ} (p r : Fin T → Fin σ → ℝ) (hp : ∀ t, IsLaw (p t)) (hr : ∀ t, IsLaw (r t)) :
    ENNReal.ofReal (l1 (prodLaw p) (prodLaw r)) ≤
      (2 * ∑ t, chi2 (p t) (r t)) ^ (1 / 2 : ℝ) := by sorry

end LowRankMisspec.RankOne

