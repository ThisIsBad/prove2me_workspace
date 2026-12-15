import Mathlib

open MeasureTheory Matrix Filter Topology
open scoped ENNReal

namespace QiFixedDesign.Concentration

noncomputable def exponentialMoment (μ : Measure ℝ) (a : ℝ) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (Real.exp (|u| ^ a)) ∂μ

def LightTail (μ : Measure ℝ) (a A : ℝ) : Prop :=
  1 < a ∧ 1 < A ∧ exponentialMoment μ a = ENNReal.ofReal A

noncomputable def kappa (a A : ℝ) : ℝ := (2 * (A - 1)) ^ (1 / a)

end QiFixedDesign.Concentration
