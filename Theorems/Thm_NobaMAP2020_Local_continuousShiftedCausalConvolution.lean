import Definitions.Def_NobaMAP2020_ScaleCandidates
open MeasureTheory Set Filter AvramDividend.Classical PerezRefracted2018
open scoped NNReal ENNReal Topology Interval
noncomputable section
set_option autoImplicit false


namespace NobaMAP2020.Local
theorem continuousShiftedCausalConvolution (V g : ℝ→ℝ) (hV0 : ∀ y<0,V y=0)
    (hVm : Monotone V) (hVn : ∀ y,0≤V y) (hVc : ContinuousOn V (Ici 0)) (b : ℝ)
    (hg : ∀ M>0,IntegrableOn (fun s=>g (b+s)) (Ioc 0 M)) :
    Continuous (fun x => ∫ y in b..x,V (x-y)*g y) := by
  sorry
end NobaMAP2020.Local

