import Mathlib
import Definitions.Def_ErrBoundQG_General_Setting

open scoped InnerProductSpace
open Filter Topology

namespace ErrBoundQG.General

theorem corollary_8_5 {n m : ℕ} (F : ErrBoundQG.ProxLin.En n → ErrBoundQG.ProxLin.En m) (hF : ContDiff ℝ 1 F)
    (Q : Set (ErrBoundQG.ProxLin.En m)) (hQ : IsClosed Q) (xbar : ErrBoundQG.ProxLin.En n)
    (htr : TransverseSet F Q xbar) (hFx : F xbar ∈ Q) :
    ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧ ∃ X ∈ 𝓝 xbar,
      ∀ x ∈ X, ∀ (A : ErrBoundQG.ProxLin.En n →L[ℝ] ErrBoundQG.ProxLin.En m) (b : ErrBoundQG.ProxLin.En m), ‖A‖ < ε → ‖A xbar + b‖ < ε →
        ∃ z : ErrBoundQG.ProxLin.En n, F z + (A z + b) ∈ Q ∧
          ‖x - z‖ ≤ γ * Metric.infDist (F x + (A x + b)) Q := by sorry

end ErrBoundQG.General

