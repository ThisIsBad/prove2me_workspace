import Definitions.Def_QAlgorithms_Papers_Independent_Advance50_P01

noncomputable section

open Filter

open scoped Topology

namespace QAlgorithms.Papers.Independent.Advance50.P01

open QAlgorithms.Papers.Independent.Information100.P71 (SupportIncluded)

open QAlgorithms.Papers.Independent.Information100.P63 (normalCDF normalQuantile tensorPower)

open QAlgorithms.Papers.Independent.Information100.P58 (testingBeta testingD)

open QAlgorithms.Papers.Independent.Dependency50.P36 (relativeEntropyFinite)

attribute [local instance] Classical.propDecidable

-- Match the universe-zero matrix indices of the pinned accepted interfaces.

variable {I : Type} [Fintype I] [DecidableEq I]

-- SupportIncluded is opened directly from the accepted Information100.P71 module.

/-- Non-nested supports, source PDF p. 5 (and relative-entropy definition p. 3).
The relative entropy is infinite; for every fixed finite first-order rate R the
optimal type-I error tends to zero under beta<=exp(-nR). This asserts a limit,
not an identically zero finite-sample error, and never forms n times infinity. -/
theorem supportFailure_arbitraryRates [Nonempty I] (rho sigma : Matrix I I ℂ)
    (hrho : IsDensityMatrix rho) (hsigma : IsDensityMatrix sigma)
    (hsupport : ¬ SupportIncluded rho sigma) :
    QuantumLoss.umegakiEntropy rho sigma hrho hsigma = ⊤ ∧
      ∀ R : ℝ, Tendsto (constrainedTypeI rho sigma R 0 (fun _ => 0)) atTop (nhds 0) := by sorry

end QAlgorithms.Papers.Independent.Advance50.P01

end

