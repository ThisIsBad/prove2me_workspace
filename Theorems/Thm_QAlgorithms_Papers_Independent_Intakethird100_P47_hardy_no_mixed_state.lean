import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P47

namespace QAlgorithms.Papers.Independent.Intakethird100.P47

open scoped ComplexConjugate

open scoped BigOperators

/-- II A, PDF p.3, citing [20]: every two-qubit density satisfying the positive-success
Hardy constraints for the fixed noncommuting bases (3) is pure. The normalized witness
is concluded, so a genuinely mixed state cannot satisfy these conditions. -/
theorem hardy_no_mixed_state (d : HardyParameters)
    (rho : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (hrho : IsDensityMatrix rho) (hHardy : HardyConditions (hardyBehavior d rho)) :
    ∃ psi : EuclideanSpace ℂ (Bool × Bool), IsState psi ∧ rho = pureDensity psi := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P47

