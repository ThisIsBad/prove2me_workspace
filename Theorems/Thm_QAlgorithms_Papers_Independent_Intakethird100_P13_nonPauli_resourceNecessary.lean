import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P13

noncomputable section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace QAlgorithms.Papers.Independent.Intakethird100.P13

attribute [local instance] Classical.propDecidable Classical.decEq

/-- arXiv:1706.05384v2 PDF p.6, Corollary 13: Bob's vector or off-diagonal
correlations are necessary; also excludes every normalized Pauli Choi resource. -/
theorem nonPauli_resourceNecessary (tau : ResourceOp) (htau : IsDensityMatrix tau)
    (p : Fin 4 → Fin 4 → ℝ) (hp : ClassicalTeleportationLaw p)
    (hnon : ¬ IsPauli (noisyTeleport tau p)) :
    (bobVector tau ≠ 0 ∨ ∃ i j : Fin 3, i ≠ j ∧ resourcePauliCorrelation tau i j ≠ 0) ∧
    ∀ w : Fin 4 → ℝ, FourOutcomeLaw w → tau ≠ normalizedQubitChoi (pauliMixture w) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P13

end

