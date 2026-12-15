import Definitions.Def_QAlgorithms_Papers_Independent_Bridge50_P30

noncomputable section

open scoped BigOperators Matrix ComplexOrder

namespace QAlgorithms.Papers.Independent.Bridge50.P30

open QAlgorithms.Papers.Independent.Information100.P50
  (M Lin choiMatrix hilbertSchmidtAdjoint)

open QAlgorithms.Papers.Independent.Claimed50.P08 (classicalEntropy)

/-- PDF p.4, Theorem 2.3. Psi is trace-preserving and CP, with no unitality
assumption. Recovery holds on every operator, not only on one input state. -/
theorem map_entropy_equality_iff_adjoint_recovery
    {N : ℕ} (hN : 0 < N) (Phi Psi : Lin N N)
    (hPhi : IsBistochastic Phi) (hPsi : IsChannel Psi) :
    mapEntropy (Phi.comp Psi) = mapEntropy Psi ↔
      (fun X => hilbertSchmidtAdjoint Phi (Phi (Psi X))) = Psi.toFun := by sorry

end QAlgorithms.Papers.Independent.Bridge50.P30

end

