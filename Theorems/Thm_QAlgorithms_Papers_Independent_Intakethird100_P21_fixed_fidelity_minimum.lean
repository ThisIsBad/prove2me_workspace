import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P21

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P21

open scoped Matrix ComplexConjugate

open Filter

open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P03
  (PureEnsemble convexRoof pureConcurrence concurrence SchmidtData schmidtVector)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF pp.8--9, (3.30)--(3.32): exact attained constrained Schmidt minimum,
including zero Schmidt probabilities at F=1/d and the equal endpoint F=1. -/
theorem fixed_fidelity_minimum (d : ℕ) (hd : 2 ≤ d) (F : ℝ)
    (hF : F ∈ Set.Icc (1 / (d : ℝ)) 1) :
    constrainedSchmidtTangle d F = explicitQ d F ∧
    IsLeast (profileValues d F) (explicitQ d F) ∧
    (∃ mu : SchmidtProbabilities d,
      mu.probability = minimizingProbabilities d F ∧
      (∑ k, Real.sqrt (mu.probability k)) = Real.sqrt ((d : ℝ) * F) ∧
      schmidtCost mu.probability = explicitQ d F) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P21

end

