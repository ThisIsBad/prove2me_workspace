import Definitions.Def_QAlgorithms_Papers_Independent_Support50_P38

noncomputable section

namespace QAlgorithms.Papers.Independent.Support50.P38

open scoped BigOperators Matrix ComplexConjugate

open Filter

open QAlgorithms.Papers.Independent.Information100.P56 (IsLaw)

open QAlgorithms.Papers.Independent.Frontier30.P12 (IsStochastic)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon labelInformation)

attribute [local instance] Classical.propDecidable

/-- PDF p.3, paragraph following (10): equivalence of affirmative answers to the two
GLOBAL questions. Neither open assertion is promoted to an unconditional theorem. -/
theorem question4_equivalence : QuestionFour ↔ QuestionFourPrime := by sorry

end QAlgorithms.Papers.Independent.Support50.P38

end

