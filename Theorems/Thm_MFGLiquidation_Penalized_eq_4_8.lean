import Mathlib
import Definitions.Def_Peng1990_SMP_Stochastic
import Definitions.Def_MFGLiquidation_Penalized_Setting
import Definitions.Def_MFGLiquidation_Penalized_Decoupled
open MeasureTheory ProbabilityTheory Filter Topology Peng1990.SMP
open scoped ENNReal NNReal

namespace MFGLiquidation.Penalized

/-- (4.8) (p. 28): under Assumption 4.1, the state component `X` of the solution of (2.3) and
(2.10) given by Proposition 2.8 lies in `ℋ_1`, i.e. `‖X*‖_1 < ∞`. -/
theorem eq_4_8 {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {D : Data Ω k} (hD : D.Standing P) (hA : D.Assumption23 P hD)
    (A : ℝ≥0 → Ω → ℝ) (ZA : Fin (k + 1) → ℝ≥0 → Ω → ℝ) (hRic : IsSingularRiccati hD A ZA)
    (h41 : Assumption41 hD A) (γ : ℝ) (hγ : 0 < γ ∧ γ < min (D.alpha P) (1 / 2))
    (X B Y : ℝ≥0 → Ω → ℝ) (ZB ZY : Fin (k + 1) → ℝ≥0 → Ω → ℝ)
    (h23 : SolvesFBSDE23 hD X Y ZY) (h210 : SolvesFBSDE210 hD A X B ZB)
    (hrel : ∀ t < D.T, Y t =ᵐ[P] fun ω => A t ω * X t ω + B t ω)
    (hcls : ClassFBSDE211 hD γ X B Y ZB ZY) :
    MemH (filtF hD) P D.T 1 X := by sorry

end MFGLiquidation.Penalized

