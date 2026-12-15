import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P47

namespace QAlgorithms.Papers.Independent.Intakethird100.P47

open scoped ComplexConjugate

open scoped BigOperators

/-- II A, PDF p.3, citing [21]: the success probability over all bases (3) has
maximum (5 sqrt(5)-11)/2, attained at the displayed alpha magnitudes. No converse
classification of all optimizers, or arbitrary-dimension self-test, is asserted. -/
theorem hardy_success_maximum :
    (∀ d : HardyParameters,
      hardyBehavior d (pureDensity (psiH d)) false false false false ≤
        (5 * Real.sqrt 5 - 11) / 2) ∧
    (∀ d : HardyParameters,
      (∀ P, ‖d.alpha P‖ = Real.sqrt ((Real.sqrt 5 - 1) / 2)) →
      hardyBehavior d (pureDensity (psiH d)) false false false false =
        (5 * Real.sqrt 5 - 11) / 2) ∧
    (∃ d : HardyParameters,
      (∀ P, ‖d.alpha P‖ = Real.sqrt ((Real.sqrt 5 - 1) / 2)) ∧
      hardyBehavior d (pureDensity (psiH d)) false false false false =
        (5 * Real.sqrt 5 - 11) / 2) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P47

