import Mathlib
import Definitions.Def_NicaiseDelayWave_Shared_MixedDomain
import Definitions.Def_NicaiseDelayWave_BoundaryStab_DelayProblem

open MeasureTheory

namespace NicaiseDelayWave.BoundaryStab

theorem proposition3_1_energy_decreasing {n : ℕ} (hn : 1 ≤ n) (D : NicaiseDelayWave.Shared.MixedDomain n)
    (μ1 μ2 τ ξ : ℝ) (hμ1 : 0 < μ1) (hμ2 : 0 < μ2) (hτ : 0 < τ) (h18 : μ2 < μ1)
    (h110 : τ * μ2 < ξ ∧ ξ < τ * (2 * μ1 - μ2)) :
    0 < min (μ1 - μ2 / 2 - ξ / (2 * τ)) (-μ2 / 2 + ξ / (2 * τ)) ∧
    ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ, IsRegularSolution D μ1 μ2 τ u →
      AntitoneOn (fun s => energy D ξ τ u s) (Set.Ici 0) ∧
      ∀ t : ℝ, 0 < t → ∃ E' : ℝ, HasDerivAt (fun s => energy D ξ τ u s) E' t ∧
        E' ≤ -(min (μ1 - μ2 / 2 - ξ / (2 * τ)) (-μ2 / 2 + ξ / (2 * τ)))
          * boundaryDissipation D τ u t := by sorry

end NicaiseDelayWave.BoundaryStab

