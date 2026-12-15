import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P43

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder

namespace QAlgorithms.Papers.Independent.Intakethird100.P43

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms.Papers.Independent.Information100.P04
  (gamma copies bellProjector negativeProjector werner)

open QAlgorithms.Papers.Independent.Information100.P30 (IsPositiveMap)

/-- PDF p.2, paragraph before Theorem 1: full transposition is positive,
trace-preserving and PPT-preserving but not completely positive. d>=2 excludes scalars. -/
theorem transpose_not_cp (d : ℕ) (hd : 2 ≤ d) :
    IsPPTMap ((Matrix.transposeLinearEquiv (Fin d × Fin d) (Fin d × Fin d) ℂ ℂ).toLinearMap) ∧
      ¬ Entanglement.IsCompletelyPositive ((Matrix.transposeLinearEquiv (Fin d × Fin d) (Fin d × Fin d) ℂ ℂ).toLinearMap) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P43

end

