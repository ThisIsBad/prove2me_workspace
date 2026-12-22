import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P21

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P21

open scoped Matrix ComplexConjugate

open Filter

open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P03
  (PureEnsemble convexRoof pureConcurrence concurrence SchmidtData schmidtVector)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF p.13: fixed-F dimension limits, including F=0 and F=1.
Using dimension n+2 removes the two nonphysical initial indices without
asserting a convergence rate or uniform convergence in F. -/
theorem large_dimension_limits (F : ℝ) (hF : F ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => tangle (isotropicDensityAtFidelity (n+2) F)) atTop (nhds (2*F)) ∧
    Tendsto (fun n : ℕ => concurrence (isotropicDensityAtFidelity (n+2) F)) atTop (nhds (Real.sqrt 2 * F)) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P21

end

