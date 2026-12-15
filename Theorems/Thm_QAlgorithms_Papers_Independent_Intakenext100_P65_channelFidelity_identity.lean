import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P65

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakenext100.P65

open MeasureTheory Filter

open QAlgorithms.Papers.Independent.Frontier18.P14 (displacementEntry)

open QAlgorithms.Papers.Independent.Dependency50.P40 (outputFirstChoi)

open scoped ComplexConjugate Matrix Topology

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

/-- PDF p.3 (1.11): both Kraus and Liouville formulas, under the squared overlap convention. -/
theorem channelFidelity_identity (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (hA : IsKrausFamily A) :
    QuditFidelity.entanglementFidelity 2 (by decide) (krausApply A) =
      (∑ k, Complex.normSq ((A k).trace)) / 4 ∧
    QuditFidelity.entanglementFidelity 2 (by decide) (krausApply A) =
      (liouville (krausApply A)).trace.re / 4 ∧
    QuditFidelity.entanglementFidelity 2 (by decide) (krausApply A) =
      effectProb (pureDensity (finiteMaxEntangled (Fin 2))) ((1 / 2 : ℂ) • outputFirstChoi (krausApply A)) := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P65

end

