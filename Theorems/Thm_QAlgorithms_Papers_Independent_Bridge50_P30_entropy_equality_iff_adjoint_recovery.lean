import Definitions.Def_QAlgorithms_Papers_Independent_Bridge50_P30

noncomputable section

open scoped BigOperators Matrix ComplexOrder

namespace QAlgorithms.Papers.Independent.Bridge50.P30

open QAlgorithms.Papers.Independent.Information100.P50
  (M Lin choiMatrix hilbertSchmidtAdjoint)

open QAlgorithms.Papers.Independent.Claimed50.P08 (classicalEntropy)

/-- PDF p.3, Theorem 2.1(i) iff (ii), including its independent proof on that page.
No structural clause (iii) is asserted. Singular density matrices are allowed. -/
theorem entropy_equality_iff_adjoint_recovery
    {N : ℕ} (hN : 0 < N) (rho : M N) (Phi : Lin N N)
    (hrho : IsDensityMatrix rho) (hPhi : IsBistochastic Phi) :
    vnEntropy (Phi rho) = vnEntropy rho ↔
      hilbertSchmidtAdjoint Phi (Phi rho) = rho := by sorry

end QAlgorithms.Papers.Independent.Bridge50.P30

end

