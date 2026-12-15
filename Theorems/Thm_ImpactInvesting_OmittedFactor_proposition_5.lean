import Mathlib
import Definitions.Def_ImpactInvesting_Portfolio_OrderStat
import Definitions.Def_ImpactInvesting_OmittedFactor_Setting

open MeasureTheory ProbabilityTheory

namespace ImpactInvesting.OmittedFactor
theorem proposition_5 {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X lam : Fin N → Ω → ℝ) (μlam σlam ρxlam ρx ρlam ρxlamt : ℝ)
    (hA2 : IsA2 P X lam μlam σlam ρxlam ρx ρlam ρxlamt) (hσ : 0 < σlam) (hρx : ρx < 1) :
    (∀ i : Fin N, P[ImpactInvesting.Portfolio.inducedOrderStatRV X lam i] - μlam
        = rhoAdj ρxlam ρx ρxlamt * σlam * P[ImpactInvesting.Portfolio.orderStatRV X i]) ∧
    (∀ i : Fin N, Var[ImpactInvesting.Portfolio.inducedOrderStatRV X lam i; P]
        = σlam ^ 2 * (1 - rhoAdj ρxlam ρx ρxlamt ^ 2
            + rhoAdj ρxlam ρx ρxlamt ^ 2 * Var[ImpactInvesting.Portfolio.orderStatRV X i; P])) ∧
    (∀ i j : Fin N, i ≠ j →
        cov[ImpactInvesting.Portfolio.inducedOrderStatRV X lam i, ImpactInvesting.Portfolio.inducedOrderStatRV X lam j; P]
          = σlam ^ 2 * rhoAdj ρxlam ρx ρxlamt ^ 2 * cov[ImpactInvesting.Portfolio.orderStatRV X i, ImpactInvesting.Portfolio.orderStatRV X j; P]
            + σlam ^ 2 * (ρlam - ρx * rhoAdj ρxlam ρx ρxlamt ^ 2)) := by sorry
end ImpactInvesting.OmittedFactor

