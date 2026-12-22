import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P23

noncomputable section

open scoped BigOperators Topology

open Filter Set MeasureTheory

namespace QAlgorithms.Papers.Independent.Intakenext100.P23

/-- Source p.27, Eq.(B.5): only the specifically constructed A is used.
The authors assert this equality without a proof; this is disclosed rather
than converted into a theorem hypothesis. -/
theorem special_theta_invariance (n : ℕ) (hn : 2 ≤ n) (eta x : ℝ)
    (heta : 0 < eta) (hx : 0 < x ∧ x < 1) :
    (specialA n).det = 1 ∧
    theta0 ((specialA n)⁻¹ * (eta⁻¹ • gammaMatrix n x) * (specialA n)⁻¹) =
      theta0 (eta⁻¹ • gammaMatrix n x) := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P23

end

