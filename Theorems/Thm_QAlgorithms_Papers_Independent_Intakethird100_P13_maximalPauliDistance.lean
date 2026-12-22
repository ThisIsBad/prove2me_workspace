import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P13

noncomputable section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace QAlgorithms.Papers.Independent.Intakethird100.P13

attribute [local instance] Classical.propDecidable Classical.decEq

/-- arXiv:1706.05384v2 PDF p.10: upper bound for every attainable channel and
attainment by always applying I; gamma=0 and gamma=1 are retained. -/
theorem maximalPauliDistance (gamma : ℝ) (h0 : 0 ≤ gamma) (h1 : gamma ≤ 1) :
    (∀ p : Fin 4 → Fin 4 → ℝ, ClassicalTeleportationLaw p →
      ∃ F : QubitMap, IsPauli F ∧
        channelDiamondDistance (noisyTeleport (normalizedQubitChoi (blochAmplitudeDamping gamma)) p) F ≤ gamma) ∧
    (∃ F : QubitMap, IsPauli F ∧
      channelDiamondDistance
        (noisyTeleport (normalizedQubitChoi (blochAmplitudeDamping gamma)) discardClassical) F = gamma) ∧
    (∀ F : QubitMap, IsPauli F → gamma ≤ channelDiamondDistance
      (noisyTeleport (normalizedQubitChoi (blochAmplitudeDamping gamma)) discardClassical) F) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P13

end

