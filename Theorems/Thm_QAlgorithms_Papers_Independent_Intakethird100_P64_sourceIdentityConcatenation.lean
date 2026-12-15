import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P64

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P64

open QAlgorithms

open QAlgorithms.Papers.Independent.Gap48.P20
  (Copies redistributionMarginal subsystemEntropy forwardApply)

open QAlgorithms.Papers.Independent.Dependency50.P48 (densityPower)

open scoped Matrix ComplexConjugate

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF p.3, unnumbered display and Fig.3: concatenate the Source-to-Alice
identity with the relative Alice-to-Bob identity for the same rho. The actual
source purification and the encoder's marginal are part of the operational test. -/
theorem sourceIdentityConcatenation {R S : Type} [Fintype R] [Fintype S]
    [Nonempty R] [Nonempty S] (phi : EuclideanSpace ℂ (R × S))
    (hphi : IsState phi) : SourceRoutingAchievable phi := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P64

end

