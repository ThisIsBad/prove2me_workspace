import Definitions.Def_QAlgorithms_Papers_Independent_Advance50_P41

noncomputable section

namespace QAlgorithms.Papers.Independent.Advance50.P41

open Filter

open scoped Topology BigOperators Matrix ComplexConjugate

attribute [local instance] Classical.propDecidable Classical.decEq

variable {X A C : Type} [Fintype A] [Fintype C]

/-- Definition 4, PDF p.3: nonempty bounded optimization, actual maximum,
and w.l.o.g. environment compression preserving both fidelity and objective.
All eps>=0 are included; existence of the maximizer is not a hypothesis. -/
theorem definition4_attainment [Countable X] (s : ProductPureSource X A C) (hs : s.Valid)
    (eps : ℝ) (heps : 0 ≤ eps) :
    (extractionValues s eps).Nonempty ∧ BddAbove (extractionValues s eps) ∧
    (∃ V : Extraction A C,
      V.environmentDimension ≤ Fintype.card A ^ 2 * Fintype.card C ^ 2 ∧
      1 - eps ≤ V.fidelity s ∧ V.objective s = extractionInformation s eps) ∧
    (∀ V : Extraction A C, 1 - eps ≤ V.fidelity s →
      ∃ U : Extraction A C,
        U.environmentDimension ≤ Fintype.card A ^ 2 * Fintype.card C ^ 2 ∧
        U.fidelity s = V.fidelity s ∧ U.objective s = V.objective s) := by sorry

end QAlgorithms.Papers.Independent.Advance50.P41

end

