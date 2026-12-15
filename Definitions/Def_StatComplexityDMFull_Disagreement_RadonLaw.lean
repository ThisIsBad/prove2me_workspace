import Mathlib

set_option autoImplicit false

namespace StatComplexityDMFull.Disagreement

/-- All inner-regular Borel probability measures, not just finite-support laws.
The ambient measurable space is required to be Borel at use sites. -/
structure RadonLaw (X : Type*) [TopologicalSpace X] [MeasurableSpace X] where
  val : MeasureTheory.Measure X
  probability : MeasureTheory.IsProbabilityMeasure val
  radon : MeasureTheory.Measure.InnerRegular val

instance {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : RadonLaw X) :
    MeasureTheory.IsProbabilityMeasure μ.val := μ.probability

/-- The actual pushforward measure; admissibility is a conclusion for discrete-model priors. -/
noncomputable def posteriorLaw {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    (μ : MeasureTheory.Measure Z) (a : Z → A) : MeasureTheory.Measure A :=
  MeasureTheory.Measure.map a μ

/-- Canonical probability of an event under an indexed random decision.
For discrete Radon model priors every preimage is measurable, even for a non-Borel decision event. -/
noncomputable def pullbackProb {Z A : Type*} [MeasurableSpace Z]
    (μ : MeasureTheory.Measure Z) (a : Z → A) (S : Set A) : ℝ :=
  (μ (a ⁻¹' S)).toReal

/-- Identification with the pushforward on the source's measurable events. -/
theorem pullbackProb_eq_map {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    (μ : MeasureTheory.Measure Z) (a : Z → A) (ha : Measurable a)
    (S : Set A) (hS : MeasurableSet S) :
    pullbackProb μ a S = ((posteriorLaw μ a) S).toReal := by
  simp only [pullbackProb, posteriorLaw, MeasureTheory.Measure.map_apply ha hS]

end StatComplexityDMFull.Disagreement
