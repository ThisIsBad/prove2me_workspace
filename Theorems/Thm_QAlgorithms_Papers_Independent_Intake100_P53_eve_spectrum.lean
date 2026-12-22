import Definitions.Def_QAlgorithms_Papers_Independent_Intake100_P53

noncomputable section

namespace QAlgorithms.Papers.Independent.Intake100.P53

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39

open scoped ComplexConjugate Matrix

attribute [local instance] Classical.propDecidable

/-- PDF pp.7--8, (42)--(44): spectrum and entropy of the constructed matrix,
including multiplicities and zeros. This does not identify a physical Gaussian
Gram matrix. Density is concluded before the entropy functional is interpreted. -/
theorem eve_spectrum (M : BinaryProductModel) :
    QAlgorithms.IsDensityMatrix (productMixture M) ∧
    (productMixture M).charpoly =
      ∏ k : Fin 4, (Polynomial.X - Polynomial.C (mixtureSpectrum M k : ℂ)) ∧
    (∀ k, 0 ≤ mixtureSpectrum M k) ∧ (∑ k, mixtureSpectrum M k) = 1 ∧
    QAlgorithms.vnEntropy (productMixture M) =
      -(∑ k : Fin 4, mixtureSpectrum M k * Real.logb 2 (mixtureSpectrum M k)) := by sorry

end QAlgorithms.Papers.Independent.Intake100.P53

end

