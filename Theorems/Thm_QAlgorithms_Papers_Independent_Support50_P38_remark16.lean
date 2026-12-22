import Definitions.Def_QAlgorithms_Papers_Independent_Support50_P38

noncomputable section

namespace QAlgorithms.Papers.Independent.Support50.P38

open scoped BigOperators Matrix ComplexConjugate

open Filter

open QAlgorithms.Papers.Independent.Information100.P56 (IsLaw)

open QAlgorithms.Papers.Independent.Frontier30.P12 (IsStochastic)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon labelInformation)

attribute [local instance] Classical.propDecidable

/-- Remark 16, PDF p.8: the improved finite alphabet bound still attains the entropy
minimum; C and D here are cardinalities, each at least two. -/
theorem remark16 {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (ha : 2 ≤ Fintype.card A) (hb : 2 ≤ Fintype.card B)
    (p : A → ℝ) (w : A → B → ℝ) (hp : IsLaw p) (hw : IsStochastic w) :
    ∃ c : DistributionCompressionCode A B 1, c.Exact w ∧
      shannon (c.messageLaw p) = exactEntropy p w 1 ∧
      c.size ≤ Fintype.card A * Fintype.card B - Fintype.card A + 1 := by sorry

end QAlgorithms.Papers.Independent.Support50.P38

end

