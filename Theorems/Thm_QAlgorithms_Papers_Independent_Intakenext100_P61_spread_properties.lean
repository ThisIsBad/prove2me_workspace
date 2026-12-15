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

/-- PDF pp.2--3, (1),(5): nonnegativity, exact flat-support criterion, strict
positivity otherwise, and tensor additivity. -/
theorem spread_properties (rho : Matrix I I ℂ) (sigma : Matrix J J ℂ)
    (hrho : IsDensityMatrix rho) (hsigma : IsDensityMatrix sigma) :
    0 ≤ spread rho ∧ (spread rho = 0 ↔ Flat rho) ∧ (¬ Flat rho → 0 < spread rho) ∧
    spread (Matrix.kronecker rho sigma) = spread rho + spread sigma := by sorry

end SpectralResults

end QAlgorithms.Papers.Independent.Intakenext100.P61

end

