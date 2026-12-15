import Mathlib
import Definitions.Def_IncInfoDebt_FallenAngel_Model

namespace IncInfoDebt.FallenAngel
open Filter

/-- Corollary 1, p. 16: both equalities of the Regime 4 default-intensity formula (32). -/
theorem corollary_1 (σ m L a : ℝ) (hP : Standing σ L) (ha : 0 < a) :
    let Λ := a / Real.sqrt (2 * Real.pi * σ ^ 2 * L ^ 3) *
      (Real.exp (-(1 / (2 * σ ^ 2 * L)) * (a + m * L) ^ 2) /
        (N ((a + m * L) / Real.sqrt (σ ^ 2 * L)) -
          Real.exp (-(2 * a * m / σ ^ 2)) *
            N ((-a + m * L) / Real.sqrt (σ ^ 2 * L))))
    Tendsto (hazardQuotient σ m L a)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds Λ) ∧
    HasDerivWithinAt (condDensity σ m L a) (2 / σ ^ 2 * Λ) (Set.Ici 0) 0 := by sorry

end IncInfoDebt.FallenAngel

