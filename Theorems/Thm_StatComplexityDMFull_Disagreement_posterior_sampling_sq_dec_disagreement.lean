import Mathlib
import Definitions.Def_StatComplexityDMFull_Disagreement_RadonLaw
import Definitions.Def_StatComplexityDMFull_Disagreement_MeanModel
import Definitions.Def_StatComplexityDMFull_Disagreement_Coefficient
import Definitions.Def_StatComplexityDMFull_Disagreement_Objective

set_option autoImplicit false

namespace StatComplexityDMFull.Disagreement

/-- Theorem 6.2 (72), p. 45, with the posterior-sampling certificate and the defined DEC.
The external reference mean need not be in the model class or its convex hull. -/
theorem posterior_sampling_sq_dec_disagreement {M A : Type*}
    [TopologicalSpace M] [DiscreteTopology M] [MeasurableSpace M] [BorelSpace M]
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    (μ : RadonLaw M) (D : MeanModel M A) (g : A → ℝ)
    (hg : Measurable g) (hgrange : ∀ a, 0 ≤ g a ∧ g a ≤ 1)
    (γ : ℝ) (hγ : Real.exp 1 ≤ γ) :
    MeasureTheory.IsProbabilityMeasure (posteriorLaw μ.val D.optimal) ∧
    MeasureTheory.Measure.InnerRegular (posteriorLaw μ.val D.optimal) ∧
    sqDEC μ.val D g γ ≤ (sqDecObjective μ.val D g γ (posteriorLaw μ.val D.optimal) : EReal) ∧
    (sqDecObjective μ.val D g γ (posteriorLaw μ.val D.optimal) : EReal) ≤
      posteriorBound μ.val D γ := by sorry

end StatComplexityDMFull.Disagreement

