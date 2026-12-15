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

/-- PDF p.2, Corollary 1: N=k+1 >= 1. The second witness is the corrected
constructed Eq.(5) object, not an independently quantified matrix. -/
theorem symmetricBackwardWitness {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (g : CovarianceBlocks n m) (hg : IsPhysicalCovariance g) (k : ℕ) (U : Cov n)
    (hU : IsCM U) (hdom : DominatesLocalCovariances (tail g (k + 1)) U U) :
    IsCM (averageWitness (tail g k) U) ∧
      DominatesLocalCovariances (tail g k) (averageWitness (tail g k) U)
        (averageWitness (tail g k) U) := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P68

end

