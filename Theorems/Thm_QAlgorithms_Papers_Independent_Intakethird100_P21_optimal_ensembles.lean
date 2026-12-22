import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P21

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P21

open scoped Matrix ComplexConjugate

open Filter

open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P03
  (PureEnsemble convexRoof pureConcurrence concurrence SchmidtData schmidtVector)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF p.13: existence of attaining isotropic decompositions with common
tangle below the breakpoint, two allowed tangle values above, and product/maximal
concurrence components. No universal classification of optimal ensembles is claimed. -/
theorem optimal_ensembles (d : ℕ) (hd : 3 ≤ d) (F : ℝ) (hF : F ∈ Set.Icc (0 : ℝ) 1) :
    (∃ e : PureEnsemble (Fin d × Fin d), IsOptimalPureEnsemble pureTangle (isotropicDensityAtFidelity d F) e ∧
      (∀ k, 0 < e.weight k →
        if F ≤ tangentPoint d then pureTangle (e.vector k) = tangle (isotropicDensityAtFidelity d F)
        else pureTangle (e.vector k) = 2*(2*(d : ℝ)-3)/((d : ℝ)*((d : ℝ)-1)) ∨
          pureTangle (e.vector k) = 2*((d : ℝ)-1)/d) ∧
      (tangentPoint d < F →
        (∑ k, if pureTangle (e.vector k) = 2*(2*(d : ℝ)-3)/((d : ℝ)*((d : ℝ)-1))
          then e.weight k else 0) = (1-F)/(1-tangentPoint d) ∧
        (∑ k, if pureTangle (e.vector k) = 2*((d : ℝ)-1)/d then e.weight k else 0) =
          (F-tangentPoint d)/(1-tangentPoint d))) ∧
    (∃ e : PureEnsemble (Fin d × Fin d), IsOptimalPureEnsemble pureConcurrence (isotropicDensityAtFidelity d F) e ∧
      (∀ k, 0 < e.weight k → IsPureProductState (e.vector k) ∨ IsMaximallyEntangled (e.vector k)) ∧
      (∑ k, if IsMaximallyEntangled (e.vector k) then e.weight k else 0) =
        (if F ≤ 1/(d : ℝ) then 0 else ((d : ℝ)*F-1)/((d : ℝ)-1))) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P21

end

