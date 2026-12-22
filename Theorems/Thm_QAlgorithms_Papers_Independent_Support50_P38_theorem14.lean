import Definitions.Def_QAlgorithms_Papers_Independent_Support50_P38

noncomputable section

namespace QAlgorithms.Papers.Independent.Support50.P38

open scoped BigOperators Matrix ComplexConjugate

open Filter

open QAlgorithms.Papers.Independent.Information100.P56 (IsLaw)

open QAlgorithms.Papers.Independent.Frontier30.P12 (IsStochastic)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon labelInformation)

attribute [local instance] Classical.propDecidable

/-- Theorem 14, PDF p.7: the ordinary fixed-error limsup rate is at most the optimized
exact encoder-entropy rate Gamma. Blocking the argument with arbitrary superletters is
implicit in the source; Gamma is not the minimum exact log-cardinality rate. -/
theorem theorem14 {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (p : A → ℝ) (w : A → B → ℝ) (hp : IsLaw p) (hw : IsStochastic w)
    (error : ℝ) (he : 0 < error) (he1 : error < 1) :
    Filter.limsup (sizeRate p w error) atTop ≤ exactEntropyRate p w := by sorry

end QAlgorithms.Papers.Independent.Support50.P38

end

