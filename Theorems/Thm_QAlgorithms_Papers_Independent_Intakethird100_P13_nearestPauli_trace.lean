import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P13

noncomputable section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace QAlgorithms.Papers.Independent.Intakethird100.P13

attribute [local instance] Classical.propDecidable Classical.decEq

/-- arXiv:1706.05384v2 PDF pp.9,14, Proposition 18: explicit attainment and
comparison against every Pauli competitor, with full trace norm and no uniqueness. -/
theorem nearestPauli_trace (u : Bool) (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1)
    (q : BlochCoordinates) (hq : q ∈ pauliTetrahedron) :
    IsPauli (closestPauli u eta q) ∧
    channelTraceDistance (pauliDamping u eta q) (closestPauli u eta q) = eta ∧
    ∀ F : QubitMap, IsPauli F → eta ≤ channelTraceDistance (pauliDamping u eta q) F := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P13

end

