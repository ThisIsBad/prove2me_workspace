import Mathlib
import Definitions.Def_QiFixedDesign_Concentration_ResidualLaw
import Definitions.Def_QiFixedDesign_Concentration_Radii
import Definitions.Def_WassersteinDRO_Duality_wassersteinDistance

open MeasureTheory Matrix Filter Topology
open scoped ENNReal

namespace QiFixedDesign.Concentration

theorem lemma_6 {p : ℕ} (x : ℕ → Fin p → ℝ) (β₀ : Fin p → ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a A : ℝ) (hTail : LightTail μ a A) (hMean : ∫ u, u ∂μ = 0)
    (hDesign : GramLimit x)
    (κ : ℝ) (hκ : (∫ u, u ^ 2 ∂μ) ≤ κ)
    (η : ℝ) (hη : 0 < η) (hη₁ : η < 1) :
    Tendsto (radiusTwo p κ η) atTop (𝓝 0) ∧
    ∀ N : ℕ, admissible x N →
      Measure.pi (fun _ : Fin N => μ)
        {ω | ENNReal.ofReal (radiusTwo p κ η N) ≤
          WassersteinDRO.Duality.wassersteinDistance 1
            (residualLaw x β₀ β₀ ω) (fittedResidualLaw x β₀ ω)} ≤ ENNReal.ofReal η := by sorry

end QiFixedDesign.Concentration

