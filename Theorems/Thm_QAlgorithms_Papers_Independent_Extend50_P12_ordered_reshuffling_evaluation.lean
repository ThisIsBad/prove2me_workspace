import Definitions.Def_QAlgorithms_Papers_Independent_Extend50_P12

noncomputable section

open scoped BigOperators Matrix ComplexOrder

namespace QAlgorithms.Papers.Independent.Extend50.P12

attribute [local instance] Classical.propDecidable

/-- Proposition 12, PDF p.7, Eq.(46), and p.14, Eq.(C5). There are n=k-1>=2
outputs, the domain where the printed ordered reshuffling sequence is defined.
The partial transpose on the last input/output-kernel site is retained.
Appendix C's cycle expansion agrees with Eq.(2), contrary to the plan's audit. -/
theorem ordered_reshuffling_evaluation (d n : ℕ) (hd : 0 < d) (hn : 2 ≤ n)
    (A : LocalMatrix d) :
    productInputContraction (r := 1) (m := n)
      (transposeRegisterSet {⟨n, by omega⟩} (permutation d (1 + n) (finRotate (1 + n))))
      ![A] =
    orderedReshuffles n hn (leadingInput n (by omega) A) := by sorry

end QAlgorithms.Papers.Independent.Extend50.P12

end

