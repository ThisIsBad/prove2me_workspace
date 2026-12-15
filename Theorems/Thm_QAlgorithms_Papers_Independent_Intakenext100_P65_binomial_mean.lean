import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P65

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakenext100.P65

open MeasureTheory Filter

open QAlgorithms.Papers.Independent.Frontier18.P14 (displacementEntry)

open QAlgorithms.Papers.Independent.Dependency50.P40 (outputFirstChoi)

open scoped ComplexConjugate Matrix Topology

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

/-- PDF p.11 (6.2): all nonnegative N,S, including the single-rail corner. -/
theorem binomial_mean (N S : ℕ) :
    (∀ mu : Fin 2, fockDomain (binomialCodeCoordinates N S mu) ∧ fockNormSq (binomialCodeCoordinates N S mu) = 1 ∧
      fockMomentDomain (binomialCodeCoordinates N S mu) 1) ∧
    fockInner (binomialCodeCoordinates N S 0) (binomialCodeCoordinates N S 1) = 0 ∧
    codeMoment (binomialCodeCoordinates N S) 1 = ((N + 1 : ℕ) : ℝ) * (S + 1) / 2 := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P65

end

