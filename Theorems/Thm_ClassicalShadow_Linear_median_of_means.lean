import Mathlib
import Definitions.Def_ClassicalShadow_Linear_Setting

namespace ClassicalShadow.Linear
theorem median_of_means {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : MeasureTheory.Measure Ω₀) [MeasureTheory.IsProbabilityMeasure P₀]
    (X : Ω₀ → ℝ) (hX : MeasureTheory.MemLp X 2 P₀)
    {K N : ℕ} (hN1 : 1 ≤ N) (Xs : Fin K → Fin N → Ω → ℝ)
    (hind : ProbabilityTheory.iIndepFun (fun p : Fin K × Fin N => Xs p.1 p.2) P)
    (hid : ∀ k j, ProbabilityTheory.IdentDistrib (Xs k j) X P P₀)
    (ε : ℝ) (hε : 0 < ε) (hN : 34 * ProbabilityTheory.variance X P₀ / ε ^ 2 ≤ N) :
    P.real {ω | ε ≤ |median (fun k => (1 / (N : ℝ)) * ∑ j, Xs k j ω) - ∫ x, X x ∂P₀|}
      ≤ 2 * Real.exp (-(K : ℝ) / 2) := by sorry
end ClassicalShadow.Linear

