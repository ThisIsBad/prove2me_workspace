import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P47

namespace QAlgorithms.Papers.Independent.Intakethird100.P47

open scoped ComplexConjugate

open scoped BigOperators

/-- II A, PDF p.3, citing [15]: no maximally entangled two-qubit state satisfies
Hardy's positive-success constraints for the bases (3). Its Bob marginal is not I2/2;
purity of any satisfying density is asserted separately in hardy_no_mixed_state. -/
theorem hardy_not_maximally_entangled (d : HardyParameters)
    (rho : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (hrho : IsDensityMatrix rho) (hHardy : HardyConditions (hardyBehavior d rho)) :
    traceLeft rho ≠ (1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P47

