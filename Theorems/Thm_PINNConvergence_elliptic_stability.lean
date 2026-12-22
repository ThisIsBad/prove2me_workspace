import Mathlib
import Definitions.Def_PINNConvergence_Basic

open MeasureTheory Filter Topology

namespace PINNConvergence

theorem elliptic_stability {d : ℕ} (hd : 1 ≤ d) (U : Set (Rd d)) (hU : IsBoundedDomain U)
    (lam0 v : ℝ) (bt : Fin d → Rd d → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (a : Fin d → Fin d → Rd d → ℝ) (b c : Fin d → Rd d → ℝ)
      (e f g : Rd d → ℝ) (Lam : ℝ), EllipticAssumption α U a b c e f g lam0 Lam v →
      (∀ x ∈ U, ctilde b e x ≤ 0) → (∀ i, ∀ x ∈ U, btilde a b c i x = bt i x) →
      (∃ u, IsClassicalSol U a b c e f g u ∧
        ∀ w, IsClassicalSol U a b c e f g w → Set.EqOn w u (closure U)) ∧
      ∀ u, IsClassicalSol U a b c e f g u → ∀ h : Rd d → ℝ, ContDiffOn ℝ 2 h U →
        ContinuousOn h (closure U) → IsHolderCk 0 α U (ellipticOp a b c e h) →
        IsHolderCk 0 α (frontier U) h →
        supNorm U (u - h) ≤ ENNReal.ofReal C *
          (supNorm U (f - ellipticOp a b c e h) + supNorm (frontier U) (g - h)) := by sorry

end PINNConvergence

