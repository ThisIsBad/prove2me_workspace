import Definitions.Def_QAlgorithms_Papers_Independent_Frontier30_P13

noncomputable section

open Filter

open QAlgorithms.Papers.Independent.Dependency50.P10 (complexify physicalCovariance)

open scoped ComplexOrder

attribute [local instance] Classical.decEq

attribute [local instance] Classical.propDecidable

namespace QAlgorithms.Papers.Independent.Frontier30.P13

/-- Appendix A, PDF p.6, Eq.(A1); Section IVB, PDF p.5: the largest feasible
scale exists and satisfies 0 < V <= 1 for finite physical CMs. Separability
and the optimizing local covariance witnesses are not assumptions. -/
theorem valueDomain {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B]
    (G : Matrix (BipPhase A B) (BipPhase A B) ℝ)
    (hG : physicalCovariance G (bipJ A B)) :
    0 < valueV G ∧ valueV G ≤ 1 ∧
    IsGreatest {p | feasibleScale G p} (valueV G) := by sorry

end QAlgorithms.Papers.Independent.Frontier30.P13

end

