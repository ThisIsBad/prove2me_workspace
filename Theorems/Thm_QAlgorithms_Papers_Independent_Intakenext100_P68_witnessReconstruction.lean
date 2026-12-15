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

/-- PDF p.2 following Thm.1: explicit backward recursion from terminal
L_(k+1), then corrected Prop.2 at gamma_0, recovers both original local CMs. -/
theorem witnessReconstruction {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (g : CovarianceBlocks n m) (hg : IsPhysicalCovariance g) (k : ℕ)
    (hstop : Uncertainty (lowerWitness (tail g k))) :
    let U := recoverFirst g k (lowerWitness (tail g k))
    let V := secondWitness g U
    IsCM U ∧ IsCM V ∧ DominatesLocalCovariances g U V := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P68

end

