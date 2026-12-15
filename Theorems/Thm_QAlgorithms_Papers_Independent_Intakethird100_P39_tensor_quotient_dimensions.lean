import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P39

namespace QAlgorithms.Papers.Independent.Intakethird100.P39

open scoped BigOperators

/-- PDF p.4, Eqs. (4)-(6): real group and homogeneous-space dimensions,
computed from their tangent spaces rather than defined by the answer. -/
theorem tensor_quotient_dimensions (m mu : ℕ) (hmu : mu ≤ m) :
    Module.finrank ℝ (specialUnitaryTangent (Fin (2 ^ m))) = 4 ^ m - 1 ∧
    Module.finrank ℝ (OneFactorQuotient (2 ^ (m - mu)) (2 ^ mu)) =
      4 ^ (m - mu) * (4 ^ mu - 1) ∧
    Module.finrank ℝ (TwoFactorQuotient (2 ^ (m - mu)) (2 ^ mu)) =
      (4 ^ (m - mu) - 1) * (4 ^ mu - 1) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P39

