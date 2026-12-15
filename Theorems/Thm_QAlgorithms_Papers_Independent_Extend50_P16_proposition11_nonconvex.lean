import Definitions.Def_QAlgorithms_Papers_Independent_Extend50_P16

noncomputable section

namespace QAlgorithms.Papers.Independent.Extend50.P16

open QAlgorithms Filter

open QAlgorithms.Papers.Independent.Dependency50.P32 (partialTranspose)

open QAlgorithms.Papers.Independent.Dependency50.P41 (maximallyEntangled)

open QAlgorithms.Papers.Independent.Information100.P80 (groupedPower)

open scoped Matrix ComplexConjugate ComplexOrder ENNReal

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF pp.20-21, Proposition 11, (S84)-(S87): actual strict Jensen
violation, with all three evaluated κ and logarithmic-negativity values. -/
theorem proposition11_nonconvex :
    IsDensityMatrix convexityFirst ∧ IsDensityMatrix convexitySecond ∧
    IsDensityMatrix convexityAverage ∧
    kappaEntanglement convexityFirst = 1 ∧ bipartiteLogNegativity convexityFirst = 1 ∧
    kappaEntanglement convexitySecond = 0 ∧ bipartiteLogNegativity convexitySecond = 0 ∧
    kappaEntanglement convexityAverage = logTwoReal (3 / 2) ∧
    bipartiteLogNegativity convexityAverage = logTwoReal (3 / 2) ∧
    (1 / 2 : EReal) * (kappaEntanglement convexityFirst + kappaEntanglement convexitySecond) <
      kappaEntanglement convexityAverage := by sorry

end QAlgorithms.Papers.Independent.Extend50.P16

end

