import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P13

noncomputable section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace QAlgorithms.Papers.Independent.Intakethird100.P13

attribute [local instance] Classical.propDecidable Classical.decEq

/-- arXiv:1706.05384v2 PDF p.8, paragraph following Theorem 16.
Both printed exceptions are included positively; this is only the Bell/Pauli protocol. -/
theorem amplitudeDamping_selfSimulation (gamma : ℝ) (h0 : 0 ≤ gamma) (h1 : gamma ≤ 1) :
    Simulable (normalizedQubitChoi (blochAmplitudeDamping gamma)) (blochAmplitudeDamping gamma) ↔
      gamma = 0 ∨ gamma = 1 := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P13

end

