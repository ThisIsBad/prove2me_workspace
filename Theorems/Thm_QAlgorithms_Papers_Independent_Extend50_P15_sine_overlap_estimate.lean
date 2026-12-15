import Definitions.Def_QAlgorithms_Papers_Independent_Extend50_P15

noncomputable section

open MeasureTheory

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QAlgorithms.Papers.Independent.Extend50.P15

open QAlgorithms.Papers.Independent.Information100.P67 (squaredFidelity)

open QAlgorithms.Papers.Independent.Information100.P56 (normalizedChoi)

open QAlgorithms.Papers.Independent.Information100.P75 (Register)

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

/-- B10 and B.4, PDF pp.22--24: a uniform remainder for the bounded shifts used in
Sdiff. Constants and threshold are chosen before M and delta. The theorem concerns raw
coefficients and does not repair or assume the invalid reference state of Theorem 1. -/
theorem sine_overlap_estimate (n0 : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ M0 : ℕ, max 1 (4 * n0 + 1) ≤ M0 ∧
      ∀ M : ℕ, M0 ≤ M → ∀ delta : ℤ, |delta| ≤ (n0 : ℤ) →
        sineOverlapError n0 M delta ≤
          (1 / 2 : ℝ) * (Real.pi * (delta : ℝ) / ((M : ℝ) + 1)) ^ 2 +
            C / (M : ℝ) ^ 3 := by sorry

end QAlgorithms.Papers.Independent.Extend50.P15

end

