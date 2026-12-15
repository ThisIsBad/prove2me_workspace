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

/-- PDF p.2, Proposition 2, for N=0 and N=k+1 respectively.
Uses corrected Eq.(5), B-C^T(A-U)^+C, rather than the dimensionally
incorrect printed B-C(A-U)^(-1)C^T. No kernel or inverse hypothesis is added. -/
theorem backwardTransport {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (g : CovarianceBlocks n m) (hg : IsPhysicalCovariance g) :
    (∀ U : Cov n, IsCM U → DominatesLocalCovariances (covarianceStep g) U U →
      IsCM (secondWitness g U) ∧ DominatesLocalCovariances g U (secondWitness g U)) ∧
    (∀ (k : ℕ) (U : Cov n), IsCM U → DominatesLocalCovariances (tail g (k + 1)) U U →
      IsCM (secondWitness (tail g k) U) ∧
      DominatesLocalCovariances (tail g k) U (secondWitness (tail g k) U)) := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P68

end

