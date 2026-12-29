import Mathlib
import Definitions.Def_Subamenable_EpiDiff_Composite

open Filter Topology

namespace Subamenable.EpiDiff

theorem theorem_3_6 {n m : ℕ} (theta : E m → EReal) (f : E n → E m)
    (xbar : E n) (htheta : ∀ y, theta y ≠ ⊥) (hdom : f xbar ∈ dom theta)
    (hstrict : HasStrictFDerivAt f (fderiv ℝ f xbar) xbar)
    (hconv : Convex ℝ {p : E m × ℝ | theta p.1 ≤ (p.2 : EReal)})
    (hlsc : ∀ᶠ y in 𝓝 (f xbar), LowerSemicontinuousAt theta y)
    (ell kappa : ℝ) (hlip : LipschitzRelativeAt theta (f xbar) ell)
    (hmsqc : MSQC theta f xbar kappa) :
    NonconvexSplitting.Shared.LimitingSubdiff (fun x => theta (f x)) xbar =
      {v | NonconvexSplitting.Shared.IsRegularSubgrad (fun x => theta (f x)) xbar v} ∧
    {v | NonconvexSplitting.Shared.IsRegularSubgrad (fun x => theta (f x)) xbar v} =
      (fderiv ℝ f xbar).adjoint ''
        NonconvexSplitting.Shared.LimitingSubdiff theta (f xbar) := by sorry

end Subamenable.EpiDiff

