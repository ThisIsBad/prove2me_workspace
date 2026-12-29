import Definitions.Def_NobaMAP2020_LocalModel
import Definitions.Def_NobaMAP2020_ScaleCandidates
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical PerezRefracted2018
open scoped NNReal ENNReal Topology Interval
noncomputable section
set_option autoImplicit false


namespace NobaMAP2020.Local
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ}
theorem remark4_3 (X : SpectrallyNegativeLevy P F) (δ q r β b : ℝ)
    (hX : Standing X δ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (hb : 0 ≤ b)
    (w : ℝ→ℝ) (hw : TerminalPayoff β w) (W WY : ScaleFamily) (hW : IsScalePair X δ W WY) :
    let v := candidateValue W WY δ β b (q+r) (phiY X δ (q+r)) (PerezYamazaki2018.mean X) r w
    ContinuousAt v 0 ∧ (¬ X.BoundedVariation → 0 < b → HasDerivAt v β 0) := by
  sorry
end NobaMAP2020.Local

