import Mathlib
import Definitions.Def_SelfReplic_Strong_Model

namespace SelfReplic.Strong

/-- Theorem 1 (Strong Replicability), p. 10. With I̲ = `Ilow` and Ī = `Ihigh` the threshold
levels of the launch inventory:
(a) if `I_L < I̲`, a trajectory with production always on and sales switched on once, depleting
the inventory exactly at `T`, is optimal;
(b) if `I̲ < I_L < Ī`, a trajectory with sales always on and production switched on once,
depleting the inventory exactly at `T`, is optimal;
(c) if `I_L > Ī`, the trajectory with sales always on and production off is optimal and leaves
inventory at `T`. Optimality is against every admissible trajectory. -/
theorem theorem_1 (P : Params) (hP : P.Standing) (hSR : P.StrongRepl)
    (Ilow Ihigh : ℝ) (hlow : IsLowLevel P Ilow) (hhigh : IsHighLevel P Ihigh) :
    (P.IL < Ilow → ∃ ts ∈ Set.Icc 0 P.T, ∃ x : Traj,
        IsOptimal P x ∧ ProdAlwaysOn P x ∧ SalesOnFrom P x ts ∧ DepletedExactlyAtT P x) ∧
    (Ilow < P.IL → P.IL < Ihigh → ∃ tp ∈ Set.Icc 0 P.T, ∃ x : Traj,
        IsOptimal P x ∧ SalesAlwaysOn P x ∧ ProdOnFrom P x tp ∧ DepletedExactlyAtT P x) ∧
    (Ihigh < P.IL → ∃ x : Traj,
        IsOptimal P x ∧ SalesAlwaysOn P x ∧ ProdAlwaysOff P x ∧ 0 < x.I P.T) := by sorry

end SelfReplic.Strong

