import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P84

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P84

open scoped Matrix ComplexConjugate ComplexOrder

attribute [local instance] Classical.propDecidable Classical.decEq

-- Pinned accepted definitions, inspected at their recorded source locations.

open QAlgorithms.Papers.Independent.Renew46.P35 (traceAdjoint)

open QAlgorithms.Papers.Independent.Dependency50.P21 (imaginaryPower marginalAB)

/-- Petz, arXiv:quant-ph/0209053v1, PDF p.7, Example 1.
The positive radius formalizes exactly the source's "modulus small enough";
it is chosen before z and no unprinted sharp boundary is imposed. -/
theorem nonprojectiveMeasurementExample (mu x : ℝ)
    (hmu0 : 0 < mu) (hmu1 : mu < 1 / 2) (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r →
      IsPOVM (exampleEffects x z) ∧
      qRelEntropy
        (measurementDensity (exampleEffects x z) (petzExampleDensity mu))
        (measurementDensity (exampleEffects x z) exampleReference) =
      qRelEntropy (petzExampleDensity mu) exampleReference := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P84

end

