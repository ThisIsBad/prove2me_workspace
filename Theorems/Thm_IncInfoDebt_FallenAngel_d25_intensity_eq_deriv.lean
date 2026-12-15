import Mathlib
import Definitions.Def_IncInfoDebt_FallenAngel_Model

namespace IncInfoDebt.FallenAngel
open Filter

/-- Equation (D.25), Online Appendix p. 18: the hazard limit equals the boundary flux. -/
theorem d25_intensity_eq_deriv (σ m L a : ℝ)
    (hP : Standing σ L) (ha : 0 < a) :
    ∃ D : ℝ, HasDerivWithinAt (condDensity σ m L a) D (Set.Ici 0) 0 ∧
      Tendsto (hazardQuotient σ m L a)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ ^ 2 / 2 * D)) := by sorry

end IncInfoDebt.FallenAngel

