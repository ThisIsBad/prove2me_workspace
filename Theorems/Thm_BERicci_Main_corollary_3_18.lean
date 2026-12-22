import Mathlib
import Definitions.Def_BERicci_Gamma_Setting
import Definitions.Def_BERicci_Main_Regular

namespace BERicci.Main

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

/-- Corollary 3.18, p. 42: BE(K,∞) is equivalent to W₂ contraction on probability densities. -/
theorem corollary_3_18 {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X]
    (m : Measure X) [SigmaFinite m]
    (E : (X → ℝ) → ℝ≥0∞) (S : ℝ → ℝ) (hS : BERicci.Gamma.IsTruncProfile S)
    (hEMS : BERicci.Gamma.IsEnergyMeasureSpace m E S) (hUpper : BERicci.Gamma.IsUpperRegular m E)
    (hexp : BERicci.Gamma.MDexp m)
    (P : ℝ → (X → ℝ) → X → ℝ) (hP : BERicci.Gamma.IsHeatSemigroup m E P)
    (P1 : ℝ → (X → ℝ) → X → ℝ) (hP1 : IsL1Extension m P P1)
    (K : ℝ) :
    BERicci.Gamma.BE m E P K 0 ↔
      ∀ t : ℝ, 0 ≤ t → ∀ f g : X → ℝ,
        Integrable f m → Integrable g m →
        0 ≤ᵐ[m] f → 0 ≤ᵐ[m] g →
        (∫ x, f x ∂m) = 1 → (∫ x, g x ∂m) = 1 →
        BERicci.Gamma.W2sq (m.withDensity (fun x => ENNReal.ofReal (P1 t f x)))
            (m.withDensity (fun x => ENNReal.ofReal (P1 t g x))) ≤
          ENNReal.ofReal (Real.exp (-2 * K * t)) *
            BERicci.Gamma.W2sq (m.withDensity (fun x => ENNReal.ofReal (f x)))
              (m.withDensity (fun x => ENNReal.ofReal (g x))) := by sorry

end BERicci.Main

