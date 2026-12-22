import Definitions.Def_QAlgorithms_Papers_Independent_Intake100_P53

noncomputable section

namespace QAlgorithms.Papers.Independent.Intake100.P53

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39

open scoped ComplexConjugate Matrix

attribute [local instance] Classical.propDecidable

/-- PDF pp.4--5, V, (13)--(17): an integral identity, not mere existence.
Imaginary announcements integrate out because the error ignores them.
Bounded conditional MI and genuine integrability are conclusions. -/
theorem mutual_information (P : CoherentHeterodyneParameters) :
    Integrable (fun z => channelMutualInformation P z.1 z.2) (announcementLaw P) ∧
    (∀ a b : ℝ × ℝ, 0 ≤ a.1 → 0 ≤ b.1 →
      channelMutualInformation P a b = 1 - QAlgorithms.binEntropy2 (bitError P a b)) ∧
    announcedMutualInformation P =
      (∫ u in Set.Ioi (0 : ℝ), ∫ y : ℝ, ∫ w in Set.Ioi (0 : ℝ), ∫ z : ℝ,
        announcementDensity P (u, y) (w, z) *
          (1 - QAlgorithms.binEntropy2 (bitError P (u, y) (w, z)))) ∧
    announcedMutualInformation P =
      (∫ u in Set.Ioi (0 : ℝ), ∫ w in Set.Ioi (0 : ℝ),
        aliceMagnitudeDensity P u * bobMagnitudeDensity P u w *
          (1 - QAlgorithms.binEntropy2 (bitError P (u, 0) (w, 0)))) ∧
    0 ≤ announcedMutualInformation P ∧ announcedMutualInformation P ≤ 1 := by sorry

end QAlgorithms.Papers.Independent.Intake100.P53

end

