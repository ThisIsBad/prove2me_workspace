import Definitions.Def_QAlgorithms_Papers_Independent_Dependency50_P19

noncomputable section

namespace QAlgorithms.Papers.Independent.Dependency50.P19

open MeasureTheory

open QAlgorithms.Papers.Independent.Information100.P32 (purity)

open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise

attribute [local instance] Classical.propDecidable Classical.decEq

/-- Theorem IV.1, PDF p.6 (proof p.9): joint one-shot FQSW in the full trace norm. -/
theorem oneShotMother {R B : Type*} [Fintype R] [Fintype B]
    [DecidableEq R] [DecidableEq B] [Nonempty R] [Nonempty B]
    (a1 a2 : ℕ) (ha1 : 0 < a1) (ha2 : 0 < a2)
    (psi : EuclideanSpace ℂ (R × (Fin (a1*a2) × B))) (hpsi : IsState psi) :
    ∃ U : Matrix.unitaryGroup (Fin (a1*a2)) ℂ,
    ∃ V : Matrix ((Fin (a1*a2) × B) × Fin a2) (Fin a1 × B) ℂ,
      IsIso V ∧
      traceNorm (idTensorSuperop (conjSuperop (motherIsometry (U : Matrix _ _ ℂ) V))
        (pureDensity psi) - oneShotTarget a1 a2 (pureDensity psi)) ≤
      2 * Real.rpow
        ((2 * (a1*a2 : ℕ) * (Fintype.card R : ℝ) / (a1 : ℝ)^2) *
          (purity (marginalRA (pureDensity psi)) +
            2 * purity (traceLeft (marginalRA (pureDensity psi))) *
              purity (traceRight (marginalRA (pureDensity psi))))) (1/4 : ℝ) := by sorry

end QAlgorithms.Papers.Independent.Dependency50.P19

end

