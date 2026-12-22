import Mathlib
import Definitions.Def_IIDMultiItem_TwoPoint_Model
import Definitions.Def_IIDMultiItem_TwoPoint_Counts

namespace IIDMultiItem.TwoPoint

/-- Lemma 3.4 (upper bound). Every DSIC, ex-post IR mechanism `M`, randomized or not, satisfies
`Rev(M) ≤ m b (1 − p^n) + E_S[c [ϕ_{c,e*}]_+]`. -/
theorem lemma_3_4 (n m : ℕ) (a b p : ℝ) (ha : 0 < a) (hab : a < b) (hp0 : 0 < p) (hp1 : p < 1)
    (M : Mechanism (Finset (Fin m)) n m) (hM : M.Feasible) (hIC : M.DSIC_IR (twoPoint a b p m)) :
    M.Rev (twoPoint a b p m) ≤ revFormula a b p n m := by sorry

end IIDMultiItem.TwoPoint

