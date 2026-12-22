import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P21

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P21

open scoped Matrix ComplexConjugate

open Filter

open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P03
  (PureEnsemble convexRoof pureConcurrence concurrence SchmidtData schmidtVector)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF p.10, (3.37): corrected concurrence is 2F-1 above 1/2;
the printed 1-2F gives -1 at F=1. Optimal ensembles are existential,
and every positive-weight component has the same pure cost. -/
theorem two_qubits (F : ℝ) (hF : F ∈ Set.Icc (0 : ℝ) 1) :
    tangle (isotropicDensityAtFidelity 2 F) = (if F ≤ 1/2 then 0 else (2*F-1)^2) ∧
    concurrence (isotropicDensityAtFidelity 2 F) = (if F ≤ 1/2 then 0 else 2*F-1) ∧
    (∀ F ∈ Set.Icc (1/2 : ℝ) 1, constrainedSchmidtTangle 2 F = (2*F-1)^2 ∧ rawC 2 F = 2*F-1) ∧
    (∃ e : PureEnsemble (Fin 2 × Fin 2), IsOptimalPureEnsemble pureTangle (isotropicDensityAtFidelity 2 F) e ∧
      IsOptimalPureEnsemble pureConcurrence (isotropicDensityAtFidelity 2 F) e ∧
      ∀ k, 0 < e.weight k → pureTangle (e.vector k) = tangle (isotropicDensityAtFidelity 2 F) ∧
        pureConcurrence (e.vector k) = concurrence (isotropicDensityAtFidelity 2 F)) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P21

end

