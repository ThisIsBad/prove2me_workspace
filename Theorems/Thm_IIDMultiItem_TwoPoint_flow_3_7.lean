import Mathlib
import Definitions.Def_IIDMultiItem_TwoPoint_Flow
import Definitions.Def_IIDMultiItem_TwoPoint_Counts
import Definitions.Def_IIDMultiItem_TwoPoint_CountFlow

namespace IIDMultiItem.TwoPoint

/-- §3.3 / §B.2: for every set `H` of items reported high by the opponents, the weights (3.7),
(a)–(c) are a flow for the two-point type space, and its virtual values are `b` on the items the
buyer reports high, `ϕ_{c,r}` with `c = d − r` on `j ∈ D \ T` (`d = |D|`, `r = |T|`, `T = S \ H`),
and at most `a` on `j ∈ H \ Q`. -/
theorem flow_3_7 (a b p : ℝ) (ha : 0 < a) (hab : a < b) (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) (H : Finset (Fin m)) :
    (countFlow p m H).IsFlow (twoPoint a b p m) ∧
    ∀ (S : Finset (Fin m)) (j : Fin m),
      (j ∈ S → (countFlow p m H).virtualValue (twoPoint a b p m) S j = b) ∧
      (j ∉ S → j ∉ H → (countFlow p m H).virtualValue (twoPoint a b p m) S j =
        phi a b p ((Finset.univ \ H).card - (S \ H).card) (S \ H).card) ∧
      (j ∉ S → j ∈ H → (countFlow p m H).virtualValue (twoPoint a b p m) S j ≤ a) := by sorry

end IIDMultiItem.TwoPoint

