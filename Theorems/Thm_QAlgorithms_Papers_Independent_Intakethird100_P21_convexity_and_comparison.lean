import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P21

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P21

open scoped Matrix ComplexConjugate

open Filter

open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P03
  (PureEnsemble convexRoof pureConcurrence concurrence SchmidtData schmidtVector)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF p.5, Section 2, and p.3, (1.4)--(1.5): convexity of concurrence,
its square and tangle; C(rho)^2<=tau(rho); both roofs attain their minima.
No LOCC claim is made for squared mixed concurrence. -/
theorem convexity_and_comparison :
    Frontier30.P30.IsConvex (fun _ _ rho => concurrence rho) ∧
    Frontier30.P30.IsConvex (fun _ _ rho => concurrence rho ^ 2) ∧
    Frontier30.P30.IsConvex (fun _ _ rho => tangle rho) ∧
    ∀ a b : ℕ, ∀ ha : 0 < a, ∀ hb : 0 < b,
      ∀ rho : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ, IsDensityMatrix rho →
        0 ≤ concurrence rho ∧ concurrence rho ^ 2 ≤ tangle rho ∧
        (∃ e : PureEnsemble (Fin a × Fin b), IsOptimalPureEnsemble pureConcurrence rho e) ∧
        (∃ e : PureEnsemble (Fin a × Fin b), IsOptimalPureEnsemble pureTangle rho e) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P21

end

