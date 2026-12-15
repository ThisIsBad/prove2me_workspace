import Definitions.Def_ShapeSOS_ConvexConsistency_Geometry

set_option autoImplicit false
open Filter MeasureTheory
open scoped BigOperators Topology MeasureTheory

namespace ShapeSOS.ConvexConsistency

theorem quadratic_minimizers (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Vec n) (c : ℝ) (hstrict : StrictConvexOn ℝ Set.univ (quadratic A b c))
    (S : Set (Vec n)) (hclosed : IsClosed S) (hconvex : Convex ℝ S)
    (xstar : Vec n) (hmin : Minimizes S (quadratic A b c) xstar)
    (x : ℕ → Vec n) (hx : ∀ j, x j ∈ S)
    (hvalues : Tendsto (fun j => quadratic A b c (x j)) atTop (𝓝 (quadratic A b c xstar))) :
    Tendsto (fun j => norm₂ (x j - xstar)) atTop (𝓝 0) := by sorry

end ShapeSOS.ConvexConsistency

