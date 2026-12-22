import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P21

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P21

open scoped Matrix ComplexConjugate

open Filter

open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P03
  (PureEnsemble convexRoof pureConcurrence concurrence SchmidtData schmidtVector)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF pp.6--7, (3.9)--(3.10): the arbitrary input is mixed.
The relaxed problem permits every component maximallyEntangledOverlap in [0,1]; only the
further raw-profile scalarConvexRoofAtFidelity bound requires the mean F>=1/d. -/
theorem fidelity_lower_bound (d : ℕ) (hd : 2 ≤ d)
    (rho : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (hrho : IsDensityMatrix rho) :
    let F := maximallyEntangledOverlap rho
    IsLeast (relaxedValues d pureTangle F) (relaxedRoof d pureTangle F) ∧
    IsLeast (relaxedValues d pureConcurrence F) (relaxedRoof d pureConcurrence F) ∧
    relaxedRoof d pureTangle F ≤ tangle rho ∧
    relaxedRoof d pureConcurrence F ≤ concurrence rho ∧
    (1 / (d : ℝ) ≤ F →
      scalarConvexRoofAtFidelity d (constrainedSchmidtTangle d) F ≤ tangle rho ∧ scalarConvexRoofAtFidelity d (rawC d) F ≤ concurrence rho) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P21

end

