import Definitions.Def_QAlgorithms_Papers_Independent_Intake100_P53

noncomputable section

namespace QAlgorithms.Papers.Independent.Intake100.P53

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39

open scoped ComplexConjugate Matrix

attribute [local instance] Classical.propDecidable

/-- PDF p.3, IV, (4)--(5): displaced-thermal heterodyne law. Realization and
density conclusions exclude the accepted constructors' fallback values.
The zero-noise and identity-channel endpoints are included. -/
theorem gaussian_output (P : CoherentHeterodyneParameters) :
    CoherentRealized ∧ ThermalRealized (1 + P.delta) ∧
    ∀ alpha : ℂ,
      HasFockMatrix (displacement ((Real.sqrt P.eta : ℂ) * alpha))
        (displacementMatrix ((Real.sqrt P.eta : ℂ) * alpha)) ∧
      IsDensity (receivedState P alpha) ∧
      (∀ beta : ℂ, husimiQ (receivedState P alpha) beta / Real.pi = heterodyneDensity P alpha beta) ∧
      Integrable (heterodyneDensity P alpha) volume ∧
      (∫ beta : ℂ, heterodyneDensity P alpha beta) = 1 ∧
      (∀ coordinate : Bool,
        let center := if coordinate then Real.sqrt P.eta * alpha.im else Real.sqrt P.eta * alpha.re
        Integrable (fun beta : ℂ =>
          ((if coordinate then beta.im else beta.re) - center) ^ 2 * heterodyneDensity P alpha beta) volume ∧
        (∫ beta : ℂ,
          ((if coordinate then beta.im else beta.re) - center) ^ 2 * heterodyneDensity P alpha beta) =
          (2 + P.delta) / 4) := by sorry

end QAlgorithms.Papers.Independent.Intake100.P53

end

