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

/-- PDF p.4, Lemma 6: arbitrary auxiliary density, including epsilon=0. -/
theorem tensor_factor_lower (tau : Matrix I I ℂ) (omega : Matrix J J ℂ)
    (htau : IsDensityMatrix tau) (homega : IsDensityMatrix omega)
    (epsilon : ℝ) (hzero : 0 ≤ epsilon) (hone : epsilon < 1) :
    smoothSpread tau (Real.sqrt epsilon) + logTwo (1 - Real.sqrt epsilon) ≤
    smoothSpread (Matrix.kronecker tau omega) epsilon := by sorry

end SpectralResults

end QAlgorithms.Papers.Independent.Intakenext100.P61

end

