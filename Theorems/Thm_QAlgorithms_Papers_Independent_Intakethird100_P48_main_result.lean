import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P48

namespace QAlgorithms.Papers.Independent.Intakethird100.P48

open scoped BigOperators TensorProduct

noncomputable section

/-- PDF p.2, Main Result (abstract p.1): one fixed local parity protocol family
distills some quantum and some post-quantum binary non-local resources. -/
theorem main_result :
    ∃ W : (n : ℕ) → ParallelProtocol n,
      (∀ n, W n = parityProtocol n) ∧
      (∃ (n : ℕ) (Q : Behavior), 1 < n ∧ IsQuantum Q ∧ StrictlyDistills (W n) Q) ∧
      (∃ (n : ℕ) (R : Behavior), 1 < n ∧ ¬ IsQuantum R ∧ StrictlyDistills (W n) R) := by sorry

end

end QAlgorithms.Papers.Independent.Intakethird100.P48

