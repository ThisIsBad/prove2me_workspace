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

/-- Schumacher--Westmoreland, quant-ph/9709058v2, PDF p.4, equation (11).
For pure active inputs, the output Holevo difference equals coherent
information of the computed average input. Joint purity and equality of
conditional output entropies are consequences, never hypotheses. -/
theorem pureEnsemble_coherentInformation_identity {Q E : Type}
    (d : PureDilation Q E) (a : CountableStateEnsemble Q)
    (hpure : ActivePure a)
    (hBob : FiniteOutputEntropies a (bobOutput d))
    (hEve : FiniteOutputEntropies a (eveOutput d)) :
    (spectralEntropyBits (bobOutput d (averageInput a))).toReal -
      (spectralEntropyBits (eveOutput d (averageInput a))).toReal =
      holevoBits a (bobOutput d) - holevoBits a (eveOutput d) := by sorry

end QAlgorithms.Papers.Independent.Gap48.P43

end

