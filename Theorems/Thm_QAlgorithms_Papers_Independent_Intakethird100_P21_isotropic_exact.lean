import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P21

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P21

open scoped Matrix ComplexConjugate

open Filter

open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P03
  (PureEnsemble convexRoof pureConcurrence concurrence SchmidtData schmidtVector)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF p.13, (3.41)--(3.42), inheriting d>=3 from p.12:
exact mixed-state tangle and I-concurrence, over the full physical F interval. -/
theorem isotropic_exact (d : ℕ) (hd : 3 ≤ d) (F : ℝ) (hF : F ∈ Set.Icc (0 : ℝ) 1) :
    IsDensityMatrix (isotropicDensityAtFidelity d F) ∧
    tangle (isotropicDensityAtFidelity d F) = tangleFormula d F ∧
    concurrence (isotropicDensityAtFidelity d F) = concurrenceFormula d F := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P21

end

