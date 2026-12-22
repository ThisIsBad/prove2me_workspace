import Definitions.Def_QAlgorithms_Papers_Independent_Dependency50_P19

noncomputable section

namespace QAlgorithms.Papers.Independent.Dependency50.P19

open MeasureTheory

open QAlgorithms.Papers.Independent.Information100.P32 (purity)

open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise

attribute [local instance] Classical.propDecidable Classical.decEq

/-- Section XI, PDF p.19: the one-shot FQSW guarantee is achievable using a
uniform Clifford randomization has the same two-copy average as Haar [29],
and a Clifford encoder achieves exactly the one-shot bound. Finiteness is a
conclusion rather than an unproved typeclass assumption. The source need not be
stabilizer. No efficient search or certification algorithm is asserted. -/
theorem cliffordMother {R B : Type*} [Fintype R] [Fintype B]
    [DecidableEq R] [DecidableEq B] [Nonempty R] [Nonempty B]
    (m1 m2 : ℕ)
    (psi : EuclideanSpace ℂ (R × (Fin (2^m1*2^m2) × B))) (hpsi : IsState psi) :
    ∃ enumeration : Fintype (Clifford.ProjectiveGroup (m1+m2)),
    letI := enumeration
    (∀ M : Matrix (Fin (2^m1*2^m2) × Fin (2^m1*2^m2))
        (Fin (2^m1*2^m2) × Fin (2^m1*2^m2)) ℂ,
      (∫ U : Matrix.unitaryGroup (Fin (2^m1*2^m2)) ℂ,
        twoCopy (U : Matrix _ _ ℂ) M ∂(Schur.unitaryHaar (2^m1*2^m2))) =
      ((Fintype.card (Clifford.ProjectiveGroup (m1+m2)) : ℂ)⁻¹) •
        ∑ g : Clifford.ProjectiveGroup (m1+m2), twoCopy (cliffordOnFactors m1 m2 g) M) ∧
    ∃ g : Clifford.ProjectiveGroup (m1+m2),
    ∃ V : Matrix ((Fin (2^m1*2^m2) × B) × Fin (2^m2)) (Fin (2^m1) × B) ℂ,
      IsIso V ∧
      traceNorm (idTensorSuperop (conjSuperop (motherIsometry (cliffordOnFactors m1 m2 g) V))
        (pureDensity psi) - oneShotTarget (2^m1) (2^m2) (pureDensity psi)) ≤
      2 * Real.rpow
        ((2 * ((2^m1*2^m2 : ℕ) : ℝ) * (Fintype.card R : ℝ) / ((2^m1 : ℕ) : ℝ)^2) *
          (purity (marginalRA (pureDensity psi)) +
            2 * purity (traceLeft (marginalRA (pureDensity psi))) *
              purity (traceRight (marginalRA (pureDensity psi))))) (1/4 : ℝ) := by sorry

end QAlgorithms.Papers.Independent.Dependency50.P19

end

