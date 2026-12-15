import Definitions.Def_QAlgorithms_Papers_Independent_Intakenext100_P65

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakenext100.P65

open MeasureTheory Filter

open QAlgorithms.Papers.Independent.Frontier18.P14 (displacementEntry)

open QAlgorithms.Papers.Independent.Dependency50.P40 (outputFirstChoi)

open scoped ComplexConjugate Matrix Topology

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

/-- PDF pp.27--28 (C3)--(C9): exact repetition-code identity, with normalized
orthogonal codewords. No amplitude-damping correction claim is added. -/
theorem permCode_fourierRepetition (d M : ℕ) (hd : 2 ≤ d) (hM : 0 < M) :
    (∀ mu : Fin d, permCode d M mu = fourierProduct d M mu) ∧
    (∀ mu nu : Fin d,
      (∑ x : Fin M → Fin d, conj (permCode d M mu x) * permCode d M nu x) =
        if mu = nu then 1 else 0) := by sorry

end QAlgorithms.Papers.Independent.Intakenext100.P65

end

