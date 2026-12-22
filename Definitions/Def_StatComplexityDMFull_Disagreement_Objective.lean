import Mathlib
import Definitions.Def_StatComplexityDMFull_Disagreement_RadonLaw
import Definitions.Def_StatComplexityDMFull_Disagreement_MeanModel
import Definitions.Def_StatComplexityDMFull_Disagreement_Coefficient

set_option autoImplicit false

namespace StatComplexityDMFull.Disagreement

/-- The true independent-model/decision objective of (70), using the square-mean divergence. -/
noncomputable def sqDecObjective {M A : Type*} [MeasurableSpace M] [MeasurableSpace A]
    (μ : MeasureTheory.Measure M) (D : MeanModel M A) (g : A → ℝ) (γ : ℝ)
    (p : MeasureTheory.Measure A) : ℝ :=
  ∫ m, (∫ a, D.mean m (D.optimal m) - D.mean m a - γ * (D.mean m a - g a) ^ 2 ∂p) ∂μ

/-- The prior-dependent dual DEC, with every source Radon decision law admissible. -/
noncomputable def sqDEC {M A : Type*} [MeasurableSpace M] [TopologicalSpace A]
    [MeasurableSpace A] (μ : MeasureTheory.Measure M) (D : MeanModel M A)
    (g : A → ℝ) (γ : ℝ) : EReal :=
  sInf {x : EReal | ∃ p : RadonLaw A, x = (sqDecObjective μ D g γ p.val : EReal)}

/-- The exact right-hand side of (72): the model supremum is inside the positive-scale infimum. -/
noncomputable def posteriorBound {M A : Type*} [MeasurableSpace M] [MeasurableSpace A]
    (μ : MeasureTheory.Measure M) (D : MeanModel M A) (γ : ℝ) : EReal :=
  ⨅ Δ : {x : ℝ // 0 < x}, ((2 * Δ.val : ℝ) : EReal) +
    ((24 * Real.log γ ^ 2 / γ : ℝ) : EReal) *
      (⨆ m : M, disagreementCoeff μ D.optimal (shiftClass (meanClass D) (D.mean m)) Δ.val γ⁻¹)

end StatComplexityDMFull.Disagreement
