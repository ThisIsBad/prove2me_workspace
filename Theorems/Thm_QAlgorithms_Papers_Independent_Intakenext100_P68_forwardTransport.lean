import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P68

noncomputable section

open MeasureTheory Filter

open scoped BigOperators Topology ComplexOrder

namespace QAlgorithms.Papers.Independent.Intakenext100.P68

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms.Papers.Independent.Dependency50.P33
  (State PureState IsSeparable IsBarycenter productCoeff)

open QAlgorithms.Papers.Independent.Dependency50.P10 (complexify)

open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex)

open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)

open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

/-- PDF p.2, Proposition 1, for N=0 and N=k+1 respectively.
Both local witnesses are CMs; singular matrices are included. -/
theorem forwardTransport {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (g : CovarianceBlocks n m) (hg : IsPhysicalCovariance g) :
    (∀ (U : Cov n) (V : Cov m), IsCM U → IsCM V → DominatesLocalCovariances g U V →
      DominatesLocalCovariances (covarianceStep g) U U) ∧
    (∀ (k : ℕ) (U V : Cov n), IsCM U → IsCM V →
      DominatesLocalCovariances (tail g k) U V → DominatesLocalCovariances (tail g (k + 1)) U U) := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P68

end

