import Mathlib
import Definitions.Def_NicaiseDelayWave_Shared_MixedDomain
import Definitions.Def_NicaiseDelayWave_BoundaryStab_DelayProblem

open MeasureTheory

namespace NicaiseDelayWave.BoundaryStab

theorem eq3_22_integrated_dissipation {n : ℕ} (hn : 1 ≤ n) (D : NicaiseDelayWave.Shared.MixedDomain n)
    (μ1 μ2 τ ξ : ℝ) (hμ1 : 0 < μ1) (hμ2 : 0 < μ2) (hτ : 0 < τ) (h18 : μ2 < μ1)
    (h110 : τ * μ2 < ξ ∧ ξ < τ * (2 * μ1 - μ2))
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (hu : IsRegularSolution D μ1 μ2 τ u)
    (T : ℝ) (hT : 0 ≤ T) :
    energy D ξ τ u T - energy D ξ τ u 0 ≤
      -(min (μ1 - μ2 / 2 - ξ / (2 * τ)) (-μ2 / 2 + ξ / (2 * τ)))
        * ∫ t in (0 : ℝ)..T, boundaryDissipation D τ u t := by sorry

end NicaiseDelayWave.BoundaryStab

