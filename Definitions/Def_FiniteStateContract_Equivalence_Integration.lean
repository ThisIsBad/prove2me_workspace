import Mathlib

open MeasureTheory
open scoped ENNReal

namespace FiniteStateContract.Equivalence
noncomputable section

/-- Graph of the signed extended Lebesgue integral. The indeterminate form
`∞ - ∞` and nonmeasurable integrands have no value; neither is assigned zero. -/
def IntegralValue {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → EReal) (v : EReal) : Prop :=
  AEMeasurable f μ ∧
  ((∫⁻ x, (f x).toENNReal ∂μ) ≠ ∞ ∨ (∫⁻ x, (-f x).toENNReal ∂μ) ≠ ∞) ∧
  v = (∫⁻ x, (f x).toENNReal ∂μ).toEReal -
    (∫⁻ x, (-f x).toENNReal ∂μ).toEReal

/-- An infimum of a partial family is defined only if every indexed value is
uniquely defined. Empty families have value `⊤`; unbounded-below families have `⊥`. -/
def InfimumValue {ι : Type*} (eligible : ι → Prop) (cost : ι → EReal → Prop)
    (v : EReal) : Prop :=
  (∀ i, eligible i → ∃! c, cost i c) ∧
    v = sInf {c | ∃ i, eligible i ∧ cost i c}

/-- Graph of a genuine inverse at a point: there must be exactly one preimage. -/
def InverseValue (U : ℝ → ℝ) (y x : ℝ) : Prop :=
  U x = y ∧ ∀ x', U x' = y → x' = x

end
end FiniteStateContract.Equivalence
