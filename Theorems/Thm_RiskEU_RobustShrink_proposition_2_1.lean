import Mathlib
import Definitions.Def_RiskEU_RobustShrink_Setting

namespace RiskEU.RobustShrink

/-- Proposition 2(1), p. 16: OOSU variance decreases with sample size and tends to zero. -/
theorem proposition_2_1 (p : Params) (hp : p.Standing) (kappa : ℝ)
    (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1) :
    (∀ T : ℕ, p.N + 7 < T → p.oosuVar (T + 1) kappa < p.oosuVar T kappa) ∧
      Filter.Tendsto (fun T : ℕ => p.oosuVar T kappa) Filter.atTop (nhds 0) := by sorry

end RiskEU.RobustShrink

