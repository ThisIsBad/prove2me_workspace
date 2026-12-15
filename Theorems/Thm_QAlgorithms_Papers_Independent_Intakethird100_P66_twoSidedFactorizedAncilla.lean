import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P66

noncomputable section

open MeasureTheory QAlgorithms ClassicalShadows

open scoped Matrix ComplexConjugate ENNReal

namespace QAlgorithms.Papers.Independent.Intakethird100.P66

attribute [local instance] Classical.propDecidable Classical.typeDecidableEq

/-- Appendix B, PDF pp.14-15, B1-B4: equality of expectation matrices for
one fresh repetition with independent choices on the two registers. The
printed Pauli-Y pointwise transpose equality is replaced by an ensemble
outcome permutation. No empirical-data equality is asserted. -/
theorem twoSidedFactorizedAncilla (n : ℕ) (hn : 0 < n) (F : BasisChoiceFrame n)
    (hF : PaperFrame F) (E : Superop (Qubits n) (Qubits n)) (hE : IsChannel E) :
    twoSidedReconstruction F E = ancillaReconstruction F E := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P66

end

