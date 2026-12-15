import Mathlib
import Definitions.Def_ProjectOutsourcing_SingleTask_Setting

namespace ProjectOutsourcing.SingleTask

theorem subcontractor_best_response (M : Model) (hM : M.Valid) (m : Form) (Ψ : ℝ × ℝ)
    (hΨ : Ψ ∈ params m) (hp : 0 ≤ Ψ.1) :
    ConcaveOn ℝ (Set.Ici 0) (subProfit M m Ψ) ∧
      ∀ r, 0 ≤ r → IsMaxOn (subProfit M m Ψ) (Set.Ici 0) r →
        HasDerivWithinAt (subProfit M m Ψ) 0 (Set.Ici 0) r := by sorry

end ProjectOutsourcing.SingleTask

