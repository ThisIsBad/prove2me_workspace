import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P48

namespace QAlgorithms.Papers.Independent.Intakethird100.P48

open scoped BigOperators TensorProduct

noncomputable section

/-- PDF p.3, Theorem 1: for every n>1 and 0<epsilon<1/2 the displayed parity
wiring is a non-locality-distillation protocol in Definition 2's strict sense. -/
theorem theorem_1 (n : ℕ) (epsilon : ℝ)
    (hn : 1 < n) (hepsilon : 0 < epsilon) (hepsilonHalf : epsilon < 1 / 2) :
    StrictlyDistills (parityProtocol n) (epsilonBox epsilon) := by sorry

end

end QAlgorithms.Papers.Independent.Intakethird100.P48

