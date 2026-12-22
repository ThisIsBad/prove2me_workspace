import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P21

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P21

open scoped Matrix ComplexConjugate

open Filter

open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P03
  (PureEnsemble convexRoof pureConcurrence concurrence SchmidtData schmidtVector)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF pp.10--11, (3.38)--(3.39): explicit qutrit formulas, tangent data,
and attaining ensembles. Sqrt(3) multiplies the full displacement.
Zero-weight components are unrestricted; at F=1 no product component is required. -/
theorem two_qutrits (F : ℝ) (hF : F ∈ Set.Icc (0 : ℝ) 1) :
    tangle (isotropicDensityAtFidelity 3 F) =
      (if F ≤ 1/3 then 0 else if F ≤ 8/9 then explicitQ 3 F else 3*(F-1)+4/3) ∧
    concurrence (isotropicDensityAtFidelity 3 F) = (if F ≤ 1/3 then 0 else Real.sqrt 3 * (F-1/3)) ∧
    explicitQ 3 (8/9) = 1 ∧ deriv (explicitQ 3) (8/9) = 3 ∧
    (∀ x ∈ Set.Ioo (1/3 : ℝ) 1,
      (deriv (explicitQ 3) x = (4/3 - explicitQ 3 x) / (1-x) ↔ x = 8/9)) ∧
    (∃ e : PureEnsemble (Fin 3 × Fin 3), IsOptimalPureEnsemble pureTangle (isotropicDensityAtFidelity 3 F) e ∧
      ∀ k, 0 < e.weight k →
        if F ≤ 8/9 then pureTangle (e.vector k) = tangle (isotropicDensityAtFidelity 3 F)
        else pureTangle (e.vector k) = 1 ∨ pureTangle (e.vector k) = 4/3) ∧
    (∃ e : PureEnsemble (Fin 3 × Fin 3), IsOptimalPureEnsemble pureConcurrence (isotropicDensityAtFidelity 3 F) e ∧
      ∀ k, 0 < e.weight k → IsPureProductState (e.vector k) ∨ IsMaximallyEntangled (e.vector k)) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P21

end

