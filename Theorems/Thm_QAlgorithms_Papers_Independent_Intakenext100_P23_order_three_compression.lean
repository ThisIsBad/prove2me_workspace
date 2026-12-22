import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P23

noncomputable section

open scoped BigOperators Topology

open Filter Set MeasureTheory

namespace QAlgorithms.Papers.Independent.Intakenext100.P23

/-- Source pp.13--14, (63)--(64) and the following complex-field F_3 formula.
The real quotient is squared in the second clause, as required for c=2. -/
theorem order_three_compression (eta x : ℝ) (heta : 0 < eta)
    (hx : 0 < x ∧ x < 1) :
    let t := Real.sqrt 3 * hypergeometricRatio (1 / 3) x
    theta0 (eta • gammaMatrix 3 x) ^ 2 = thetaTriple (eta * t) / 2 ∧
    replicaFactor 3 eta x ^ 2 =
      thetaTriple (eta * t) * thetaTriple (t / eta) /
        (4 * hypergeometricF (1 / 3) x ^ 4) := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P23

end

