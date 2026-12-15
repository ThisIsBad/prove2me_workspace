import Mathlib
import Definitions.Def_PGLandscape_Closure_MDP
import Definitions.Def_PGLandscape_Closure_Conditions

namespace PGLandscape.Closure

open MeasureTheory ProbabilityTheory

theorem policy_gradient_theorem {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MDP S A) {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (πθ : EuclideanSpace ℝ (Fin d) → MPolicy S A) (hΘ : IsPolicyClass M Θ πθ)
    (hC0 : Condition0 M Θ πθ) (θ : EuclideanSpace ℝ (Fin d)) (hθ : θ ∈ Θ) :
    (∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ θ ∈ U ∧ ContDiffOn ℝ 1 (lossParam M πθ) U) ∧
      gradient (lossParam M πθ) θ = gradient (piObjective M πθ θ) θ := by sorry

end PGLandscape.Closure

