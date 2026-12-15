import Definitions.Def_QAlgorithms_Papers_Independent_Extend50_P12

noncomputable section

open scoped BigOperators Matrix ComplexOrder

namespace QAlgorithms.Papers.Independent.Extend50.P12

attribute [local instance] Classical.propDecidable

/-- Example 6, PDF p.6, Eq.(37), with the fixed Eq.(2) cycle convention.
The printed kernel is that convention's forward five-cycle with site 2
transposed, as a direct coordinate substitution verifies. -/
theorem example6_threeToTwo (d : ℕ) (hd : 0 < d) (X1 X2 X3 : LocalMatrix d) :
    productInputContraction (r := 3) (m := 2)
      (transposeRegisterSet {1} (permutation d 5 (finRotate 5))) ![X1, X2, X3] =
    transposeRegisterSet {1}
      (reshuffleTwo (homogeneousTensorPair (X3 * X2.transpose * X1) 1)) := by sorry

end QAlgorithms.Papers.Independent.Extend50.P12

end

