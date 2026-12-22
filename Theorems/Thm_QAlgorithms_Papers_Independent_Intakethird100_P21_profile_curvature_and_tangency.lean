import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P21

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P21

open scoped Matrix ComplexConjugate

open Filter

open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P03
  (PureEnsemble convexRoof pureConcurrence concurrence SchmidtData schmidtVector)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF pp.12--13, (3.40) and tangent calculation: one interior inflection,
unique supporting tangent before F=1, and closed-domain concavity of c_d.
The restriction d>=3 excludes q_2''=8. -/
theorem profile_curvature_and_tangency (d : ℕ) (hd : 3 ≤ d) :
    (∀ x ∈ Set.Ioo (1 / (d : ℝ)) 1,
      DifferentiableAt ℝ (explicitQ d) x ∧ DifferentiableAt ℝ (deriv (explicitQ d)) x) ∧
    (∃ b ∈ Set.Ioo (1 / (d : ℝ)) 1,
      deriv (deriv (explicitQ d)) b = 0 ∧
      (∀ x ∈ Set.Ioo (1 / (d : ℝ)) b, 0 < deriv (deriv (explicitQ d)) x) ∧
      (∀ x ∈ Set.Ioo b 1, deriv (deriv (explicitQ d)) x < 0)) ∧
    ConcaveOn ℝ (Set.Icc (1 / (d : ℝ)) 1) (rawC d) ∧
    explicitQ d (tangentPoint d) = 2 * (2*(d : ℝ)-3) / ((d : ℝ)*((d : ℝ)-1)) ∧
    deriv (explicitQ d) (tangentPoint d) = 2*d / ((d : ℝ)-1) ∧
    (∀ x ∈ Set.Ioo (1 / (d : ℝ)) 1,
      (deriv (explicitQ d) x =
        (2*((d : ℝ)-1)/d - explicitQ d x) / (1-x) ↔ x = tangentPoint d)) ∧
    (∀ F ∈ Set.Icc (1 / (d : ℝ)) 1,
      explicitQ d (tangentPoint d) + (2*d/((d : ℝ)-1))*(F-tangentPoint d) ≤
        explicitQ d F) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P21

end

