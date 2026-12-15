import Mathlib
import Definitions.Def_WassVarReg_Boundary_Setting

open MeasureTheory Filter Topology
open scoped ENNReal

namespace WassVarReg.Boundary

/-- Lemma EC.5, first inequality, p. ec4, with the constant `M √(t/(2n))` that its proof
(McDiarmid) gives; the page prints `M √(2t/n)`. `ℜ_n(H)` is `E_⊗[ℜ_n(H)]`, as in the proof. -/
theorem lemma_EC_5 {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (Ptrue : ProbabilityMeasure Z) (n : ℕ) (hn : 0 < n)
    (H : Set (Z → ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (hH : ∀ h ∈ H, Measurable h ∧ ∀ z, 0 ≤ h z ∧ h z ≤ M)
    (hmeas : RademacherMeasurable n Ptrue H)
    (t : ℝ) (ht : 0 < t) :
    MinimaxWass.DataDep.sampleLaw n Ptrue
      {ω | ¬ ∀ h ∈ H, (1 / (n : ℝ)) * ∑ i : Fin n, h (ω i) ≤
        (∫ z, h z ∂(Ptrue : Measure Z)) + 2 * rademacher n Ptrue H +
          M * Real.sqrt (t / (2 * n))} ≤
      ENNReal.ofReal (Real.exp (-t)) := by sorry

end WassVarReg.Boundary

