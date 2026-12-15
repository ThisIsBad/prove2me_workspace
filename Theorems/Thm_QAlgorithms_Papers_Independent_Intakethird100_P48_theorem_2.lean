import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P48

namespace QAlgorithms.Papers.Independent.Intakethird100.P48

open scoped BigOperators TensorProduct

noncomputable section

/-- PDF p.3, Theorem 2: some 0<delta<epsilon<1/2 quantum resource is strictly
distilled by NDP_n for some n>1. Quantum refers to the entire behavior. -/
theorem theorem_2 :
    ∃ (epsilon delta : ℝ) (n : ℕ),
      0 < delta ∧ delta < epsilon ∧ epsilon < 1 / 2 ∧ 1 < n ∧
      IsQuantum (parameterBox epsilon delta) ∧
      StrictlyDistills (parityProtocol n) (parameterBox epsilon delta) := by sorry

end

end QAlgorithms.Papers.Independent.Intakethird100.P48

