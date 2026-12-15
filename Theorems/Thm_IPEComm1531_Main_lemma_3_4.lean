import Mathlib
import Definitions.Def_IPEComm1531_Main_Addresses

namespace IPEComm1531.Main

/-- Lemma 3.4 (separated addresses), p.8, for the deterministic map of Appendix C. -/
theorem lemma_3_4 (C : ℝ) :
    ∃ N : ℕ, ∀ r d : ℕ, N ≤ r → (d : ℝ) ≤ C * Real.logb 2 r →
      ∀ σ σ' : Bits d, σ ≠ σ' →
        (r : ℝ) ≤ 5 * (distance (address r d σ) (address r d σ') : ℝ) := by sorry

end IPEComm1531.Main

