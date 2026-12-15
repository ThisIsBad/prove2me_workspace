import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P48

namespace QAlgorithms.Papers.Independent.Intakethird100.P48

open scoped BigOperators TensorProduct

noncomputable section

/-- PDF p.3, consequence of Theorem 1: exact amplification and limit 3,
non-quantum realizability, and crossing Tsirelson from the printed resource interval.
No finite-copy attainment of 3 is asserted. -/
theorem epsilon_limit (epsilon : ℝ)
    (hepsilon : 0 < epsilon) (hepsilonHalf : epsilon < 1 / 2) :
    (∀ n : ℕ, 0 < n →
      nonlocality (parallelOutputLaw (parityProtocol n) (epsilonBox epsilon)) =
        3 - (1 - 2 * epsilon) ^ n) ∧
    Filter.Tendsto
      (fun n : ℕ => nonlocality (parallelOutputLaw (parityProtocol n) (epsilonBox epsilon)))
      Filter.atTop (nhds 3) ∧
    ¬ IsQuantum (epsilonBox epsilon) ∧
    (epsilon ≤ Real.sqrt 2 - 1 →
      nonlocality (epsilonBox epsilon) ≤ 2 * Real.sqrt 2 ∧
      ∃ n : ℕ, 1 < n ∧
        2 * Real.sqrt 2 < nonlocality (parallelOutputLaw (parityProtocol n) (epsilonBox epsilon))) := by sorry

end

end QAlgorithms.Papers.Independent.Intakethird100.P48

