import Definitions.Def_ShapeSOS_ConvexConsistency_Algebra

set_option autoImplicit false
open Filter MeasureTheory
open scoped BigOperators Topology MeasureTheory

namespace ShapeSOS.ConvexConsistency

theorem hessian_perturbation (n : ℕ) (hn : 0 < n) (d : ℕ) (hd : 1 ≤ d) :
    RobustPMI.Hierarchy.IsSOSPoly
      (jointQuadratic (RobustPMI.Hierarchy.hessian (theta n d)) - phi n d) := by sorry

end ShapeSOS.ConvexConsistency

