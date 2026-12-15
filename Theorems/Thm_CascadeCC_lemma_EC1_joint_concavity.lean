import Mathlib
import Definitions.Def_CascadeCC_Analysis

namespace CascadeCC

variable {J : ℕ}

/-- Lemma EC.1, p.ec5 (SSRN abstract_id=3362921): R^D_tj(σ_j, z) is jointly concave in (σ_j, z).

**Formalization Note** The domain is σ, z ≥ 0, the set the recursion stays in, and `n` is the number of
remaining periods. `Rev` is a supremum, so no optimal solution is assumed. -/
theorem lemma_EC1_joint_concavity (M : Instance J) (n j : ℕ) :
    ConcaveOn ℝ {p : (Fin n → ℝ) × (Fin J → ℝ) | 0 ≤ p.1 ∧ 0 ≤ p.2}
      (fun p => Rev M n j p.1 p.2) := by sorry

end CascadeCC

