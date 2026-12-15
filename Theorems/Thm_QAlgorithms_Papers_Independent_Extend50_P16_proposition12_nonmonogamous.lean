import Definitions.Def_QAlgorithms_Papers_Independent_Extend50_P16

noncomputable section

namespace QAlgorithms.Papers.Independent.Extend50.P16

open QAlgorithms Filter

open QAlgorithms.Papers.Independent.Dependency50.P32 (partialTranspose)

open QAlgorithms.Papers.Independent.Dependency50.P41 (maximallyEntangled)

open QAlgorithms.Papers.Independent.Information100.P80 (groupedPower)

open scoped Matrix ComplexConjugate ComplexOrder ENNReal

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF p.21, Proposition 12, (S89)-(S94): the computed marginals both
have entanglement log_2(3/2), whereas the A:BC value is one. -/
theorem proposition12_nonmonogamous :
    IsDensityMatrix monogamyWhole ∧ IsDensityMatrix monogamyAB ∧
    IsDensityMatrix monogamyAC ∧
    kappaEntanglement monogamyWhole = 1 ∧
    kappaEntanglement monogamyAB = logTwoReal (3 / 2) ∧
    kappaEntanglement monogamyAC = logTwoReal (3 / 2) ∧
    bipartiteLogNegativity monogamyAB = logTwoReal (3 / 2) ∧
    bipartiteLogNegativity monogamyAC = logTwoReal (3 / 2) ∧
    kappaEntanglement monogamyWhole < kappaEntanglement monogamyAB + kappaEntanglement monogamyAC := by sorry

end QAlgorithms.Papers.Independent.Extend50.P16

end

