import Definitions.Def_QAlgorithms_Papers_Independent_Claimed50_P04

namespace QAlgorithms.Papers.Independent.Claimed50.P04

noncomputable section

open Set

attribute [local instance 100] LieRing.ofAssociativeRing

open QAlgorithms.Papers.Independent.Frontier30.P26
  (Invariant LieAdmissible ClosedCone CompactlyEmbedded CompactCartan Hermitian bracketSpan
    TubeType)

attribute [local instance] QAlgorithms.Papers.Independent.Claimed50.P04.lieNormedGroup

attribute [local instance] QAlgorithms.Papers.Independent.Claimed50.P04.lieNormedSpace

section LieDefinitions

variable {G : Type*} [LieRing G] [LieAlgebra ℝ G] [FiniteDimensional ℝ G]

/-- Remark 3.1(a), PDF p. 15: zero extension is fixed before the coadjoint orbit. -/
theorem coadjoint_description (ha : LieAdmissible (G := G))
    (P : SpindlerPresentation (G := G))
    (f : (LieAlgebra.center ℝ G) →ₗ[ℝ] ℝ) (hf : ScalarConvex P f) :
    Wf P f = CoadjointDual P f := by sorry

end LieDefinitions

end

end QAlgorithms.Papers.Independent.Claimed50.P04

