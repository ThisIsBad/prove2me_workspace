import Mathlib
import Definitions.Def_ImpactInvesting_Portfolio_OrderStat
import Definitions.Def_ImpactInvesting_OmittedFactor_Setting

open MeasureTheory ProbabilityTheory

namespace ImpactInvesting.OmittedFactor
theorem variance_induced {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X lam : Fin N → Ω → ℝ) (μlam σlam ρxlam ρx ρlam ρxlamt : ℝ)
    (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (hσ : 0 < σlam) (hρx : ρx < 1) :
    ∀ i : Fin N, Var[ImpactInvesting.Portfolio.inducedOrderStatRV X lam i; P]
      = σlam ^ 2 * (1 - rhoAdj ρxlam ρx ρxlamt ^ 2
          + rhoAdj ρxlam ρx ρxlamt ^ 2 * Var[ImpactInvesting.Portfolio.orderStatRV X i; P]) := by sorry
end ImpactInvesting.OmittedFactor

