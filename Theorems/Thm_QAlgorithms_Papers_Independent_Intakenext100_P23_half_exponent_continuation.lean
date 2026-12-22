import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P23

noncomputable section

open scoped BigOperators Topology

open Filter Set MeasureTheory

namespace QAlgorithms.Papers.Independent.Intakenext100.P23

/-- Source p.31, (D.12)--(D.13): integrable positive-real-n function for
alpha=1/2, agreement at positive integers, and the derivative pi/8 at one.
No quotient by n-1 is evaluated at n=1. -/
theorem half_exponent_continuation :
    (∀ n : ℝ, 0 < n → IntegrableOn (halfPIntegrand n) (Ioi 0)) ∧
    (∀ n : ℕ, 1 ≤ n → halfPContinuation (n : ℝ) = replicaP n (1 / 2)) ∧
    HasDerivAt halfPContinuation (Real.pi / 8) 1 ∧
    IntegrableOn halfPDerivativeIntegrand (Ioi 0) ∧
    (1 / Real.pi) * (∫ t in Ioi (0 : ℝ), halfPDerivativeIntegrand t) =
      Real.pi / 8 := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P23

end

