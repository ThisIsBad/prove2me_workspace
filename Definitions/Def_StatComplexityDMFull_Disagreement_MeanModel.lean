import Mathlib

set_option autoImplicit false

namespace StatComplexityDMFull.Disagreement

/-- Mean-reward data of the source models. No reward-observation kernel is needed by (72).
Every source kernel supplies these measurable bounded means and its selected argmax. -/
structure MeanModel (M A : Type*) [MeasurableSpace A] where
  mean : M → A → ℝ
  optimal : M → A
  range : ∀ m a, 0 ≤ mean m a ∧ mean m a ≤ 1
  measurable : ∀ m, Measurable (mean m)
  maximizing : ∀ m a, mean m a ≤ mean m (optimal m)

/-- The actual induced mean class, not an unrelated ambient function class. -/
def meanClass {M A : Type*} [MeasurableSpace A] (D : MeanModel M A) : Set (A → ℝ) :=
  Set.range D.mean

/-- Pointwise subtraction uses the sign in the source's F - g. -/
def shiftClass {A : Type*} (F : Set (A → ℝ)) (g : A → ℝ) : Set (A → ℝ) :=
  (fun f a => f a - g a) '' F

end StatComplexityDMFull.Disagreement
