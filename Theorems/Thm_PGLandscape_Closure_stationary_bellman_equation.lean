import Mathlib
import Definitions.Def_PGLandscape_Closure_MDP
import Definitions.Def_PGLandscape_Closure_Conditions

namespace PGLandscape.Closure

open MeasureTheory ProbabilityTheory

theorem stationary_bellman_equation {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MDP S A) {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (πθ : EuclideanSpace ℝ (Fin d) → MPolicy S A) (hΘ : IsPolicyClass M Θ πθ)
    (hC0 : Condition0 M Θ πθ) (hC2 : Condition2A M Θ πθ) (θ : EuclideanSpace ℝ (Fin d))
    (hstat : IsStationary (lossParam M πθ) Θ θ) :
    ∫ s, costToGo M (πθ θ) s ∂(occupancy M (πθ θ)) = piObjective M πθ θ θ ∧
      ∀ θ' ∈ Θ, ∫ s, costToGo M (πθ θ) s ∂(occupancy M (πθ θ)) ≤ piObjective M πθ θ θ' := by sorry

end PGLandscape.Closure

