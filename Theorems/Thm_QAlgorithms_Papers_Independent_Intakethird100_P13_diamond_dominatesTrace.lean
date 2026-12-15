import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P13

noncomputable section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace QAlgorithms.Papers.Independent.Intakethird100.P13

attribute [local instance] Classical.propDecidable Classical.decEq

/-- arXiv:1706.05384v2 PDF pp.9,14, Lemma 25: two actual qubit channels,
normalized density inputs and the full trace norm on both sides. -/
theorem diamond_dominatesTrace (E F : QubitMap) (hE : IsChannel E) (hF : IsChannel F) :
    channelTraceDistance E F ≤ channelDiamondDistance E F := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P13

end

