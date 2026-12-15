import Mathlib
import Definitions.Def_PGLandscape_Closure_MDP
import Definitions.Def_PGLandscape_Closure_Conditions

namespace PGLandscape.Closure

open MeasureTheory ProbabilityTheory

theorem stationary_iff_optimal {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : MDP S A) (πstar : MPolicy S A) (hopt : IsOptimal M πstar)
    (hA1 : Assumption1 M πstar) (hA2 : Assumption2 M) {d : ℕ}
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (πθ : EuclideanSpace ℝ (Fin d) → MPolicy S A)
    (hΘ : IsPolicyClass M Θ πθ) (hC0 : Condition0 M Θ πθ) (hC1 : Condition1 M Θ πθ)
    (hC2 : Condition2A M Θ πθ) :
    (∀ θ ∈ Θ, ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ θ ∈ U ∧
        ContDiffOn ℝ 1 (lossParam M πθ) U) ∧
      ∀ θ ∈ Θ, (IsStationary (lossParam M πθ) Θ θ ↔ loss M (πθ θ) = loss M πstar) := by sorry

end PGLandscape.Closure

