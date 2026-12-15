import Definitions.Def_QAlgorithms_Papers_Independent_Advance50_P31

noncomputable section

open MeasureTheory

open scoped ENNReal BigOperators

namespace QAlgorithms.Papers.Independent.Advance50.P31

open QAlgorithms.Papers.Independent.Dependency50.P13 (IsTraceClass operatorTrace)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {I : Type*} [Countable I]

/-- PDF p.14, Eqs.(83)--(86): the semiclassical energy density is derived from
phase-space volume, rather than posited as a power function. The pushforward
formulates the source's delta-function integral without distributional notation.
Its normalization A is constructed from d, gamma and m. The density vanishes on
nonpositive energies; no exact discrete spectral counting identity is asserted. -/
theorem power_law_phase_space_density
    (d : ℕ) (hd : 0 < d) (gamma m : ℝ)
    (hgamma : 0 < gamma) (hm : 0 < m) :
    ∃ A : ℝ, 0 < A ∧ Measurable (powerLawPhaseSpaceEnergy d gamma m) ∧
      Measure.map (powerLawPhaseSpaceEnergy d gamma m) volume =
        volume.withDensity (fun energy : ℝ => ENNReal.ofReal
          (if 0 < energy then densityOfStates A (trapExponent d gamma) energy else 0)) := by sorry

end QAlgorithms.Papers.Independent.Advance50.P31

end

