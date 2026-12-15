import Definitions.Def_QAlgorithms_Papers_Independent_Bridge50_P30

noncomputable section

open scoped BigOperators Matrix ComplexOrder

namespace QAlgorithms.Papers.Independent.Bridge50.P30

open QAlgorithms.Papers.Independent.Information100.P50
  (M Lin choiMatrix hilbertSchmidtAdjoint)

open QAlgorithms.Papers.Independent.Claimed50.P08 (classicalEntropy)

/-- PDF p.3, Section 2 opening: a bi-stochastic operation does not decrease
von Neumann entropy. The displayed source inequality is non-strict. -/
theorem bistochastic_entropy_monotonicity
    {N : ℕ} (hN : 0 < N) (rho : M N) (Phi : Lin N N)
    (hrho : IsDensityMatrix rho) (hPhi : IsBistochastic Phi) :
    vnEntropy rho ≤ vnEntropy (Phi rho) := by sorry

end QAlgorithms.Papers.Independent.Bridge50.P30

end

