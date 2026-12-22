import Definitions.Def_QAlgorithms_Papers_Independent_Intake100_P53

noncomputable section

namespace QAlgorithms.Papers.Independent.Intake100.P53

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39

open scoped ComplexConjugate Matrix

attribute [local instance] Classical.propDecidable

/-- PDF pp.4--5, V, (6)--(12),(16)--(17): the induced public law, uniform
sign marginals, symmetric conditional channel, logistic error and marginal
densities. Axis values are the continuous extension; null-axis duplicate sign
labels are not positive mass in the pushforward-measure identity. -/
theorem binary_channels (P : CoherentHeterodyneParameters) :
    announcementLaw P = (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).withDensity
      (fun z => ENNReal.ofReal
        (if 0 ≤ z.1.1 ∧ 0 ≤ z.2.1 then announcementDensity P z.1 z.2 else 0)) ∧
    ∀ (a b : ℝ × ℝ), 0 ≤ a.1 → 0 ≤ b.1 →
      0 < announcementDensity P a b ∧
      bitError P a b = 1 / (1 + Real.exp (8 * Real.sqrt P.eta * a.1 * b.1 / (2 + P.delta))) ∧
      0 ≤ bitError P a b ∧ bitError P a b ≤ 1 / 2 ∧
      (∀ i j : Bool, signKernel P a b i j =
        (if i = j then 1 - bitError P a b else bitError P a b) / 2) ∧
      (∀ i : Bool, (∑ j : Bool, signKernel P a b i j) = 1 / 2 ∧
        (∑ j : Bool, signKernel P a b j i) = 1 / 2) ∧
      aliceAnnouncementDensity P a =
        Real.exp (-(a.1 ^ 2 + a.2 ^ 2) / (2 * P.kappa)) / (Real.pi * P.kappa) ∧
      announcementDensity P a b = aliceAnnouncementDensity P a * bobAnnouncementDensity P a b ∧
      (∫ y : ℝ, aliceAnnouncementDensity P (a.1, y)) = aliceMagnitudeDensity P a.1 ∧
      (∫ y : ℝ, bobAnnouncementDensity P a (b.1, y)) = bobMagnitudeDensity P a.1 b.1 := by sorry

end QAlgorithms.Papers.Independent.Intake100.P53

end

