import Definitions.Def_QAlgorithms_Papers_Independent_Bridge50_P30

noncomputable section

open scoped BigOperators Matrix ComplexOrder

namespace QAlgorithms.Papers.Independent.Bridge50.P30

open QAlgorithms.Papers.Independent.Information100.P50
  (M Lin choiMatrix hilbertSchmidtAdjoint)

open QAlgorithms.Papers.Independent.Claimed50.P08 (classicalEntropy)

/-- PDF p.6, Corollary 3.2. The p.5 conventions allow zero probabilities and
zero matrix entries. The transpose is the ordinary real transpose, acting on columns. -/
theorem shannon_entropy_equality_iff_transpose_recovery
    {N : ℕ} (hN : 0 < N) (p : Fin N → ℝ)
    (B : Matrix (Fin N) (Fin N) ℝ)
    (hp : p ∈ stdSimplex ℝ (Fin N))
    (hB : B ∈ doublyStochastic ℝ (Fin N)) :
    classicalEntropy (B.mulVec p) = classicalEntropy p ↔
      B.transpose.mulVec (B.mulVec p) = p := by sorry

end QAlgorithms.Papers.Independent.Bridge50.P30

end

