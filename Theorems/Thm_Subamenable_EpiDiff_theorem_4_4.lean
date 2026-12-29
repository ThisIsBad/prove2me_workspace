import Mathlib
import Definitions.Def_Subamenable_EpiDiff_Composite

namespace Subamenable.EpiDiff

theorem theorem_4_4 {n m : ℕ} (phi : E n → EReal) (theta : E m → EReal)
    (f : E n → E m) (xbar : E n)
    (h : IsFullySubamenableRep phi theta f xbar) :
    NonconvexSplitting.Shared.LimitingSubdiff phi xbar = proxSubdiff phi xbar ∧
    (∀ w ∈ tangentCone (f ⁻¹' dom theta) xbar,
      ∃ c : ℝ, subderiv phi xbar w = (c : EReal) ∧
        (secondTangentSet
          {p : E n × ℝ | phi p.1 ≤ (p.2 : EReal)}
          (xbar, (phi xbar).toReal) (w, c)).Nonempty) ∧
    ∀ vbar ∈ NonconvexSplitting.Shared.LimitingSubdiff phi xbar,
      criticalCone phi xbar vbar = dom (secondSubderiv phi xbar vbar) := by sorry

end Subamenable.EpiDiff

