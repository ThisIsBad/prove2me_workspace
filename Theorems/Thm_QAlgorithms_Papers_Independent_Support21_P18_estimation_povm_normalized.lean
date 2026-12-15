import Definitions.Def_QAlgorithms_Papers_Independent_Support21_P18

noncomputable section

namespace QAlgorithms.Papers.Independent.Support21.P18

open MeasureTheory Filter

open scoped ComplexConjugate Matrix ComplexOrder Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

/-- PDF p.2, Eq.(3) and its normalization paragraph: a normalized positive
coherent-state POVM on the symmetric space, not the full 2^N dimensional space.
The identity test operator in the source has trace N+1, not trace one. -/
theorem estimation_povm_normalized (N : ℕ) (hN : 1 ≤ N) :
    (∃ P : Measurements.DensityPOVM (SymmetricBasis N) (EuclideanSpace ℂ (Fin 2)),
      P.reference = pureLaw ∧ P.density = estimationEffect N ∧
      ∀ (rho : Matrix (SymmetricBasis N) (SymmetricBasis N) ℂ) (hrho : IsDensityMatrix rho),
        Measurements.bornLaw (Measurements.densityOperatorPOVM P) rho hrho =
          estimationLaw N rho) ∧
    Integrable (estimationEffect N) pureLaw ∧
    (∀ phi : EuclideanSpace ℂ (Fin 2), (estimationEffect N phi).PosSemidef) ∧
    (∫ phi, estimationEffect N phi ∂pureLaw) = 1 ∧
    (∀ rho : Matrix (SymmetricBasis N) (SymmetricBasis N) ℂ, IsDensityMatrix rho →
      Integrable (fun phi => (estimationWeight N rho phi).re) pureLaw ∧
      (∀ phi, 0 ≤ (estimationWeight N rho phi).re) ∧
      (∫ phi, (estimationWeight N rho phi).re ∂pureLaw) = 1 ∧
      estimationLaw N rho Set.univ = 1) ∧
    (∀ phi psi : EuclideanSpace ℂ (Fin 2), IsState phi → IsState psi →
      (estimationWeight N (pureDensity (symmetricQubitKet N psi)) phi).re =
        ((N : ℝ) + 1) * ‖inner ℂ phi psi‖ ^ (2 * N)) := by sorry

end QAlgorithms.Papers.Independent.Support21.P18

end

