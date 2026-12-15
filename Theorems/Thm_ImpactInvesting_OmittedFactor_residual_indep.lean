import Mathlib
import Definitions.Def_ImpactInvesting_Portfolio_OrderStat
import Definitions.Def_ImpactInvesting_OmittedFactor_Setting

open MeasureTheory ProbabilityTheory

namespace ImpactInvesting.OmittedFactor
theorem residual_indep {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X lam : Fin N → Ω → ℝ) (μlam σlam ρxlam ρx ρlam ρxlamt : ℝ)
    (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (hσ : 0 < σlam) (hρx : ρx < 1) :
    IndepFun
      (fun ω i => lam i ω - rhoAdj ρxlam ρx ρxlamt * σlam * X i ω
        - ((ρxlam + ((N : ℝ) - 1) * ρxlamt) / (1 + ((N : ℝ) - 1) * ρx) - rhoAdj ρxlam ρx ρxlamt) * σlam
          * ((1 / (N : ℝ)) * ∑ j, X j ω))
      (fun ω i => X i ω) P := by sorry
end ImpactInvesting.OmittedFactor

