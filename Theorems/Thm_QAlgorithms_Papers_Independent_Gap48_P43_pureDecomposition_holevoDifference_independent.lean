import Definitions.Def_QAlgorithms_Papers_Independent_Gap48_P43

noncomputable section

open MeasureTheory

open scoped ENNReal BigOperators

namespace QAlgorithms.Papers.Independent.Gap48.P43

open QAlgorithms.RealRegisters (Hilbert)

open QAlgorithms.Papers.Independent.Dependency50.P33
  (State PureState productCoeff)

open QAlgorithms.Papers.Independent.Frontier18.P01
  (CountableStateEnsemble boundedConjugation traceSecond traceFirst)

open QAlgorithms.Papers.Independent.Frontier18.P18
  (boundedOperator operatorCoeff)

open QAlgorithms.Papers.Independent.Claimed50.P35 (spectralEntropyBits)

open QAlgorithms.Papers.Independent.Frontier30.P10 (HilbertPOVM)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- Schumacher--Westmoreland, quant-ph/9709058v2, PDF p.5, paragraph after (12).
Two pure discrete decompositions with the same computed average have the same
Holevo difference. No nonconstant dependence of either individual chi is asserted. -/
theorem pureDecomposition_holevoDifference_independent {Q E : Type}
    (d : PureDilation Q E) (a b : CountableStateEnsemble Q)
    (ha : ActivePure a) (hb : ActivePure b)
    (haverage : averageInput a = averageInput b)
    (haBob : FiniteOutputEntropies a (bobOutput d))
    (haEve : FiniteOutputEntropies a (eveOutput d))
    (hbBob : FiniteOutputEntropies b (bobOutput d))
    (hbEve : FiniteOutputEntropies b (eveOutput d)) :
    holevoBits a (bobOutput d) - holevoBits a (eveOutput d) =
      holevoBits b (bobOutput d) - holevoBits b (eveOutput d) := by sorry

end QAlgorithms.Papers.Independent.Gap48.P43

end

