import Definitions.Def_QAlgorithms_Papers_Independent_Advance50_P09

noncomputable section

open Filter Set

open scoped Topology Matrix ComplexConjugate ComplexOrder ENNReal

attribute [local instance] Classical.propDecidable Classical.decEq

namespace QAlgorithms.Papers.Independent.Advance50.P09

open QAlgorithms.Papers.Independent.Information100.P53 (fidelity)

open QAlgorithms.Papers.Independent.Information100.P63 (logTwo)

/-- PDF p.4, Lemma 1, Eq.(25): operator-smoothed min monotonicity, including eps = 0
and the infinite zero-effect branch eps >= 1. -/
theorem smoothMin_sepp_monotone {m : ℕ} (H J : MultipartiteSystem m) (rho : MultipartiteOperator H)
    (hrho : IsDensityMatrix rho) (eps : ℝ) (heps : 0 ≤ eps)
    (Phi : Superop (ProductBasis H) (ProductBasis J)) (hPhi : IsSEPP Phi) :
    operatorSmoothMinEntanglement (Phi rho) eps ≤ operatorSmoothMinEntanglement rho eps := by sorry

end QAlgorithms.Papers.Independent.Advance50.P09

end

