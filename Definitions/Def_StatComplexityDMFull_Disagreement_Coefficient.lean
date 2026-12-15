import Mathlib
import Definitions.Def_StatComplexityDMFull_Disagreement_RadonLaw

set_option autoImplicit false

namespace StatComplexityDMFull.Disagreement

/-- The inner decision is a fresh independent index, not the outer decision. -/
noncomputable def squareMoment {Z A : Type*} [MeasurableSpace Z]
    (μ : MeasureTheory.Measure Z) (a : Z → A) (f : A → ℝ) : ℝ :=
  ∫ z, (f (a z)) ^ 2 ∂μ

/-- Strict outer threshold and non-strict squared-moment threshold of (71). -/
def disagreementEvent {Z A : Type*} [MeasurableSpace Z]
    (μ : MeasureTheory.Measure Z) (a : Z → A) (F : Set (A → ℝ)) (d s : ℝ) : Set A :=
  {x | ∃ f ∈ F, d < |f x| ∧ squareMoment μ a f ≤ s ^ 2}

/-- (71), evaluated under the law of a(z). Extended suprema have no real-default collapse.
On a general index space its random variables and events obey the explicit hypotheses of E.2.
On a discrete Radon model space the preimage gives the canonical atomic event probability. -/
noncomputable def disagreementCoeff {Z A : Type*} [MeasurableSpace Z]
    (μ : MeasureTheory.Measure Z) (a : Z → A) (F : Set (A → ℝ)) (Δ₀ ε₀ : ℝ) : EReal :=
  max 1 (sSup {x : EReal | ∃ d s : ℝ, Δ₀ ≤ d ∧ ε₀ ≤ s ∧
    x = ((d ^ 2 / s ^ 2 * pullbackProb μ a (disagreementEvent μ a F d s) : ℝ) : EReal)})

end StatComplexityDMFull.Disagreement
