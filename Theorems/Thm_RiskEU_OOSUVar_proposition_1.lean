import Mathlib
import Definitions.Def_RiskEU_OOSUVar_Setting

namespace RiskEU.OOSUVar

open MeasureTheory ProbabilityTheory Matrix

theorem proposition_1 {N T : ℕ} (M : Market N) (hM : M.Standing T)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (r : Fin T → Ω → EuclideanSpace ℝ (Fin N)) (hr : M.IsGaussianSample P r)
    (κ : ℝ) (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    MemLp (fun ω => M.U (M.wShrink κ (sampleData r ω))) 2 P ∧
    variance (fun ω => M.U (M.wShrink κ (sampleData r ω))) P =
      varGMV M.gamma T N M.sigmaG2 M.psi2 + Delta M.gamma T N M.sigmaG2 M.psi2 κ ∧
    MemLp (fun ω => M.U (wHatG (sampleData r ω))) 2 P ∧
    variance (fun ω => M.U (wHatG (sampleData r ω))) P =
      varGMV M.gamma T N M.sigmaG2 M.psi2 := by sorry

end RiskEU.OOSUVar

