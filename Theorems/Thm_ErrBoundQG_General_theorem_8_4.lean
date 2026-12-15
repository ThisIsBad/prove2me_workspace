import Mathlib
import Definitions.Def_ErrBoundQG_General_Setting

open scoped InnerProductSpace
open Filter Topology

namespace ErrBoundQG.General

theorem theorem_8_4 {n m : ℕ} (G : ErrBoundQG.ProxLin.En n → Set (ErrBoundQG.ProxLin.En m))
    (hG : IsClosed {p : ErrBoundQG.ProxLin.En n × ErrBoundQG.ProxLin.En m | p.2 ∈ G p.1})
    (xbar : ErrBoundQG.ProxLin.En n) (ybar : ErrBoundQG.ProxLin.En m) (hreg : ∃ l : ℝ, IsMetricRegularAround G xbar ybar l) :
    ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧ ∃ X ∈ 𝓝 xbar, ∃ Y ∈ 𝓝 ybar,
      ∀ (A : ErrBoundQG.ProxLin.En n →L[ℝ] ErrBoundQG.ProxLin.En m) (b : ErrBoundQG.ProxLin.En m), ‖A‖ < ε →
        ∀ x ∈ X, ∀ u ∈ Y, ∀ v ∈ affPert G A b x,
          (setInv (affPert G A b) ((A xbar + b) + u)).Nonempty ∧
            Metric.infDist x (setInv (affPert G A b) ((A xbar + b) + u)) ≤
              γ * ‖((A xbar + b) + u) - v‖ := by sorry

end ErrBoundQG.General

