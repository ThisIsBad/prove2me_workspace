import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P23

noncomputable section

open scoped BigOperators Topology

open Filter Set MeasureTheory

namespace QAlgorithms.Papers.Independent.Intakenext100.P23

/-- Source p.27, Eq.(B.6), correcting the k=0 lower limit printed in (59)
on p.13 to k=1 as explicitly printed in (B.6). The exponent is -(n-1)/2. -/
theorem dual_period_transformation (n : ℕ) (hn : 2 ≤ n) (eta x : ℝ)
    (heta : 0 < eta) (hx : 0 < x ∧ x < 1) :
    theta0 (eta • dualGammaMatrix n x) =
      eta ^ (-((n - 1 : ℕ) : ℝ) / 2) * Real.sqrt (betaProduct n x) *
        theta0 (eta⁻¹ • gammaMatrix n x) := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P23

end

