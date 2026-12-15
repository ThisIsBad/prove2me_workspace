import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P64

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P64

open QAlgorithms

open QAlgorithms.Papers.Independent.Gap48.P20
  (Copies redistributionMarginal subsystemEntropy forwardApply)

open QAlgorithms.Papers.Independent.Dependency50.P48 (densityPower)

open scoped Matrix ComplexConjugate

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF p.2, (8): the entropy balance of every normalized finite tripartite pure
state. Purity and normalization are provided by the vector and IsState, rather
than by assuming complementary entropy equalities. -/
theorem pureStateEntropyBalance {R A B : Type}
    [Fintype R] [Fintype A] [Fintype B] [Nonempty R] [Nonempty A] [Nonempty B]
    (psi : EuclideanSpace ℂ (R × (A × B))) (hpsi : IsState psi) :
    feedbackEntropyA psi = (1 / 2 : ℝ) * mutualRA psi + (1 / 2 : ℝ) * mutualAB psi := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P64

end

