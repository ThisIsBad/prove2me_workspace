import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P66

noncomputable section

open MeasureTheory QAlgorithms ClassicalShadows

open scoped Matrix ComplexConjugate ENNReal

namespace QAlgorithms.Papers.Independent.Intakethird100.P66

attribute [local instance] Classical.propDecidable Classical.typeDecidableEq

/-- Section II, PDF p.2, Eq.(7), PDF p.4: one unbiased unnormalized Choi
snapshot for any CPTP process. A snapshot need not be positive, pure or CPTP. -/
theorem unbiasedChoiSnapshots (n : ℕ) (hn : 0 < n) (F : BasisChoiceFrame (n + n))
    (hF : PaperFrame F) (E : Superop (Qubits n) (Qubits n)) (hE : IsChannel E) :
    meanChoiSnapshot F E = processChoi E := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P66

end

