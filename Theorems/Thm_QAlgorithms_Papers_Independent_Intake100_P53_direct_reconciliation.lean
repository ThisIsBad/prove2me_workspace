import Definitions.Def_QAlgorithms_Papers_Independent_Intake100_P53

noncomputable section

namespace QAlgorithms.Papers.Independent.Intake100.P53

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39

open scoped ComplexConjugate Matrix

attribute [local instance] Classical.propDecidable

/-- PDF pp.7--8, VII A, (45)--(49): unitary equivalence, both zero roots,
conditional entropy and DR Holevo formula for the product construction. -/
theorem direct_reconciliation (M : BinaryProductModel) :
    (∀ i, QAlgorithms.IsDensityMatrix (productDR M i)) ∧
    (∃ U : Matrix.unitaryGroup (Bool × Bool) ℂ,
      productDR M false = (U : Matrix (Bool × Bool) (Bool × Bool) ℂ) *
        productDR M true * (U : Matrix (Bool × Bool) (Bool × Bool) ℂ).conjTranspose) ∧
    (∀ i, (productDR M i).charpoly = Polynomial.X ^ 2 *
      ∏ k : Fin 2, (Polynomial.X - Polynomial.C (conditionalSpectrum M.q M.e k : ℂ))) ∧
    QAlgorithms.vnEntropy (productDR M false) = QAlgorithms.vnEntropy (productDR M true) ∧
    QAlgorithms.vnEntropy (productDR M false) =
      -(∑ k : Fin 2, conditionalSpectrum M.q M.e k * Real.logb 2 (conditionalSpectrum M.q M.e k)) ∧
    productHolevoDR M = QAlgorithms.vnEntropy (productMixture M) -
      QAlgorithms.vnEntropy (productDR M false) := by sorry

end QAlgorithms.Papers.Independent.Intake100.P53

end

