import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P23

noncomputable section

open scoped BigOperators Topology

open Filter Set MeasureTheory

namespace QAlgorithms.Papers.Independent.Intakenext100.P23

/-- Source p.15, Eq.(71). The logarithm is of the square of the ENTIRE
quantity 2n sin(pi ell/n), independent of block start and sign. -/
theorem winding_coefficient_identity (n ell : ℕ) (hn : 2 ≤ n)
    (hell : 1 ≤ ell ∧ ell < n) (a : Fin (n - ell)) (s : Bool) :
    2 / (n : ℝ) * (∑ k : Fin (n - 1),
      Real.sin (Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 *
      windingConstant (((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) *
      QAlgorithms.Papers.Independent.Information100.P37.quadratic (cosineMatrix n (k.val + 1) (n - 1))
        (fun j => (windingBlock n ell a.val s j : ℝ))) =
    -Real.log ((2 * (n : ℝ) * Real.sin (Real.pi * (ell : ℝ) / (n : ℝ))) ^ 2) := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P23

end

