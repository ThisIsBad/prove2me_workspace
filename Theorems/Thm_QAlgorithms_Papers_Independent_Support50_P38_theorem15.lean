import Definitions.Def_QAlgorithms_Papers_Independent_Support50_P38

noncomputable section

namespace QAlgorithms.Papers.Independent.Support50.P38

open scoped BigOperators Matrix ComplexConjugate

open Filter

open QAlgorithms.Papers.Independent.Information100.P56 (IsLaw)

open QAlgorithms.Papers.Independent.Frontier30.P12 (IsStochastic)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon labelInformation)

attribute [local instance] Classical.propDecidable

/-- Theorem 15, PDF p.8: attainment of minimum encoder entropy with bounded cardinality.
SOURCE CORRECTION: printed CD-1 is replaced by max(1,CD-1), since C=D=1 requires one
normalized message symbol. Every nonsingleton printed bound is retained. -/
theorem theorem15 {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (p : A → ℝ) (w : A → B → ℝ) (hp : IsLaw p) (hw : IsStochastic w) :
    ∃ c : DistributionCompressionCode A B 1, c.Exact w ∧
      shannon (c.messageLaw p) = exactEntropy p w 1 ∧
      c.size ≤ max 1 (Fintype.card A * Fintype.card B - 1) := by sorry

end QAlgorithms.Papers.Independent.Support50.P38

end

