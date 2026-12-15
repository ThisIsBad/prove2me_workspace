import Mathlib
import Definitions.Def_CascadeCC_Analysis

namespace CascadeCC

variable {J : ℕ}

/-- Lemma 4, p.20 (SSRN abstract_id=3362921), corrected: DET has a stationary optimal solution, when r_j
is continuous on [0, u].

**Formalization Note** Continuity at 0 is added, since `r j 0 = 0`: without it the supremum need not be
attained (u = 1, J = 2, λ = ζ_j = T = 1, y large, r₁(α) = (1 − α)(1 + 2α), r₂ = 100 r₁). -/
theorem lemma_4_stationary_optimum (M : Instance J)
    (hr : ∀ j, ContinuousOn (M.r j) (Set.Icc 0 M.u)) (T : ℕ) (hT : 0 < T) (y : Fin J → ℝ)
    (hy : ∀ j, 0 ≤ y j) : ∃ a : Fin J → ℝ, IsStationaryOptimal M T y a := by sorry

end CascadeCC

