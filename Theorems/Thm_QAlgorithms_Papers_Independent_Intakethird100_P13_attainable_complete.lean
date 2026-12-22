import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P13

noncomputable section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace QAlgorithms.Papers.Independent.Intakethird100.P13

attribute [local instance] Classical.propDecidable Classical.decEq

/-- arXiv:1706.05384v2 PDF pp.7--8, Theorem 16, converse paragraph and vertex proof.
Corrected endpoint clauses use the physical simulator rather than undefined 0/0 vertices.
No decomposition uniqueness is asserted. -/
theorem attainable_complete :
    (∀ gamma : ℝ, 0 < gamma → gamma < 1 → ∀ E : QubitMap, IsChannel E →
      (Simulable (normalizedQubitChoi (blochAmplitudeDamping gamma)) E ↔
        ∃ u : Bool, ∃ eta : ℝ, ∃ q : BlochCoordinates,
          0 ≤ eta ∧ eta ≤ gamma ∧ q ∈ attainableRegion gamma eta ∧
          E = pauliDamping u eta q)) ∧
    (∀ E : QubitMap, IsChannel E →
      (Simulable (normalizedQubitChoi (blochAmplitudeDamping 0)) E ↔ IsPauli E)) ∧
    (∀ E : QubitMap, IsChannel E →
      (Simulable (normalizedQubitChoi (blochAmplitudeDamping 1)) E ↔
        ∃ z : ℝ, -1 ≤ z ∧ z ≤ 1 ∧ E = axialReplacement z)) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P13

end

