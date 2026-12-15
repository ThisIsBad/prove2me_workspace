import Definitions.Def_QAlgorithms_Papers_Independent_Extend50_P12

noncomputable section

open scoped BigOperators Matrix ComplexOrder

namespace QAlgorithms.Papers.Independent.Extend50.P12

attribute [local instance] Classical.propDecidable

/-- Example 11, PDF pp.7-8, Eq.(45). Both the explicit summed matrix-unit kernel
and the two ordered reshufflings are retained. Under Eq.(2), the named forward
four-cycle expands exactly as its printed kernel; no cycle correction is made. -/
theorem example11_rankOne (d : ℕ) (hd : 0 < d) (alpha beta : Fin d) :
    let L := productInputContraction (r := 1) (m := 3)
      (transposeRegisterSet {3} (permutation d 4 (finRotate 4))) ![Matrix.single alpha beta (1 : ℂ)]
    L = rankOneThreeOutput alpha beta ∧
      L = reshuffleSites 2 0 (reshuffleSites 2 1
        (leadingInput 3 (by omega) (Matrix.single alpha beta (1 : ℂ)))) := by sorry

end QAlgorithms.Papers.Independent.Extend50.P12

end

