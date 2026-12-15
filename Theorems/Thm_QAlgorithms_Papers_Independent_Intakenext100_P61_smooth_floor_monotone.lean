import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P61

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakenext100.P61

open scoped Matrix ComplexConjugate

open QAlgorithms.Papers.Independent.Information100.P63 (logTwo)

open QAlgorithms.Papers.Independent.Dependency50.P35 (supportRank)

open QAlgorithms.Papers.Independent.Bridge50.P40 (entropyInfinity)

open QAlgorithms.Papers.Independent.Information100.P53 (fidelity)

attribute [local instance] Classical.propDecidable

section SpectralResults

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- PDF p.4, (10)--(11): the floor is log(1-epsilon), which can be negative. -/
theorem smooth_floor_monotone (rho : Matrix I I ℂ) (hrho : IsDensityMatrix rho)
    (epsilon epsilonSmall : ℝ) (hsmall : 0 ≤ epsilonSmall)
    (horder : epsilonSmall < epsilon) (hone : epsilon < 1) :
    logTwo (1 - epsilon) ≤ smoothSpread rho epsilon ∧
    smoothSpread rho epsilon ≤ smoothSpread rho epsilonSmall := by sorry

end SpectralResults

end QAlgorithms.Papers.Independent.Intakenext100.P61

end

