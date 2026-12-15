import Mathlib
import Definitions.Def_NicaiseDelayWave_Shared_MixedDomain
import Definitions.Def_NicaiseDelayWave_BoundaryStab_DelayProblem

open MeasureTheory

namespace NicaiseDelayWave.BoundaryStab

theorem eq3_6_energy_identity {n : ℕ} (hn : 1 ≤ n) (D : NicaiseDelayWave.Shared.MixedDomain n)
    (μ1 μ2 τ ξ : ℝ) (hμ1 : 0 < μ1) (hμ2 : 0 < μ2) (hτ : 0 < τ) (hξ : 0 < ξ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (hu : IsRegularSolution D μ1 μ2 τ u)
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => energy D ξ τ u s)
      (-μ1 * ∫ x in D.ΓN, ut u x t ^ 2 ∂D.σ
        - μ2 * ∫ x in D.ΓN, ut u x t * ut u x (t - τ) ∂D.σ
        + ξ / (2 * τ) * ∫ x in D.ΓN, ut u x t ^ 2 ∂D.σ
        - ξ / (2 * τ) * ∫ x in D.ΓN, ut u x (t - τ) ^ 2 ∂D.σ) t := by sorry

end NicaiseDelayWave.BoundaryStab

