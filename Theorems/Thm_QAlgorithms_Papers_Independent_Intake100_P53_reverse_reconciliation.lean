import Definitions.Def_QAlgorithms_Papers_Independent_Intake100_P53

noncomputable section

namespace QAlgorithms.Papers.Independent.Intake100.P53

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39

open scoped ComplexConjugate Matrix

attribute [local instance] Classical.propDecidable

/-- PDF p.8, VII B, (50)--(53): reverse conditional spectrum and Holevo formula.
Printed epsilon_+,epsilon_+ means epsilon_+,epsilon_-. In (51), the lower-right
|c+|² of the first pure factor must be |c-|², as constructed from (38)--(39),(50).
Both source corrections require independent moderation; no physical exponents
are repaired or silently assumed here. -/
theorem reverse_reconciliation (M : BinaryProductModel) :
    (∀ j, QAlgorithms.IsDensityMatrix (productRR M j)) ∧
    (∃ U : Matrix.unitaryGroup (Bool × Bool) ℂ,
      productRR M false = (U : Matrix (Bool × Bool) (Bool × Bool) ℂ) *
        productRR M true * (U : Matrix (Bool × Bool) (Bool × Bool) ℂ).conjTranspose) ∧
    (∀ j, (productRR M j).charpoly = Polynomial.X ^ 2 *
      ∏ k : Fin 2, (Polynomial.X - Polynomial.C (conditionalSpectrum M.p M.e k : ℂ))) ∧
    QAlgorithms.vnEntropy (productRR M false) = QAlgorithms.vnEntropy (productRR M true) ∧
    QAlgorithms.vnEntropy (productRR M false) =
      -(∑ k : Fin 2, conditionalSpectrum M.p M.e k * Real.logb 2 (conditionalSpectrum M.p M.e k)) ∧
    productHolevoRR M = QAlgorithms.vnEntropy (productMixture M) -
      QAlgorithms.vnEntropy (productRR M false) := by sorry

end QAlgorithms.Papers.Independent.Intake100.P53

end

