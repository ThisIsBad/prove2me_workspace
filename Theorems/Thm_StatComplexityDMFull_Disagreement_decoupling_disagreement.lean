import Mathlib
import Definitions.Def_StatComplexityDMFull_Disagreement_RadonLaw
import Definitions.Def_StatComplexityDMFull_Disagreement_Coefficient

set_option autoImplicit false

namespace StatComplexityDMFull.Disagreement

/-- Lemma E.2 (140), p. 104, including every nonnegative radius and every Radon index law.
The measurability hypotheses concern the absolute/squared evaluations and positive-scale events;
boundedness then ensures genuine integrability of every displayed expectation. -/
theorem decoupling_disagreement {Z A : Type*} [TopologicalSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace A]
    (μ : RadonLaw Z) (F : Set (A → ℝ)) (R : ℝ) (hR : 0 ≤ R)
    (hF : ∀ f ∈ F, ∀ a, |f a| ≤ R)
    (fz : Z → A → ℝ) (hfz : ∀ z, fz z ∈ F) (a : Z → A) (ha : Measurable a)
    (hsections : ∀ f ∈ F, MeasureTheory.AEStronglyMeasurable (fun z => (f (a z)) ^ 2) μ.val)
    (hdiag : MeasureTheory.AEStronglyMeasurable (fun z => |fz z (a z)|) μ.val)
    (hcross : MeasureTheory.AEStronglyMeasurable (fun zz : Z × Z => (fz zz.1 (a zz.2)) ^ 2)
      (μ.val.prod μ.val))
    (hevents : ∀ d s : ℝ, 0 < d → 0 < s → MeasureTheory.NullMeasurableSet
      (a ⁻¹' disagreementEvent μ.val a F d s) μ.val)
    (γ : ℝ) (hγ : 0 < γ) :
    ((∫ z, |fz z (a z)| ∂μ.val : ℝ) : EReal) ≤
      (⨅ Δ : {x : ℝ // 0 < x}, ((2 * Δ.val : ℝ) : EReal) +
        ((6 * Real.log (max (R * γ) (Real.exp 1)) ^ 2 / γ : ℝ) : EReal) *
          disagreementCoeff μ.val a F Δ.val γ⁻¹) +
      ((γ * (∫ z, (∫ z', (fz z (a z')) ^ 2 ∂μ.val) ∂μ.val) : ℝ) : EReal) := by sorry

end StatComplexityDMFull.Disagreement

