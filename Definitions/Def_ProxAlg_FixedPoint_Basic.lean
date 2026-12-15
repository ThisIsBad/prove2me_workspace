import Mathlib
import Definitions.Def_MoreauProx_Decomposition_ConvexDuality

namespace ProxAlg.FixedPoint

open scoped InnerProductSpace

/-- The subdifferential in Parikh--Boyd (2.3), defined at points of the effective
domain. Testing all `z` is equivalent to testing `z` in that domain for functions
with no `-∞` values: outside it the right side is `⊤`. -/
def subdifferential {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | f x < ⊤ ∧ ∀ z, f x + ((⟪y, z - x⟫_ℝ : ℝ) : EReal) ≤ f z}

end ProxAlg.FixedPoint
