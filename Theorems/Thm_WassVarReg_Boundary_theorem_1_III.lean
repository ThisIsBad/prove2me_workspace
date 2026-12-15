import Mathlib
import Definitions.Def_WassVarReg_Boundary_Setting

open MeasureTheory Filter Topology
open scoped ENNReal

namespace WassVarReg.Boundary

/-- Theorem 1(III), first display, p. 8. `hD`: each `D_f` is closed and `P_true`-null
(Assumption 1, p. 6); `hguard`: measurability guard for the classes `I_ρ`. -/
theorem theorem_1_III {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z]
    (Ptrue : ProbabilityMeasure Z) (F : Set (Z → ℝ)) (D : (Z → ℝ) → Set Z)
    (hD : ∀ f ∈ F, IsClosed (D f) ∧ (Ptrue : Measure Z) (D f) = 0)
    (hguard : ∀ (n : ℕ) (ρ : ℝ), RademacherMeasurable n Ptrue (indicatorClass ρ F D))
    (hA3 : Assumption3 Ptrue F D) :
    ∃ ρbar > 0, ∃ C > 0, ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t → ∀ ρ : ℝ, 0 ≤ ρ → ρ < ρbar →
      MinimaxWass.DataDep.sampleLaw n Ptrue
        {ω | ¬ ∀ f ∈ F, (1 / (n : ℝ)) * ∑ i : Fin n, WassVarReg.PInf.boundaryGap ρ (D f) (ω i) ≤
          C * ρ ^ 2 + 2 * ρ * rademacher n Ptrue (indicatorClass ρ F D) +
            ρ * Real.sqrt (t / (2 * n))} ≤
        ENNReal.ofReal (Real.exp (-t)) := by sorry

end WassVarReg.Boundary

