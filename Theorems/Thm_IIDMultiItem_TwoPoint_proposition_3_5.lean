import Mathlib
import Definitions.Def_IIDMultiItem_TwoPoint_Model
import Definitions.Def_IIDMultiItem_TwoPoint_Counts
import Definitions.Def_IIDMultiItem_TwoPoint_Auction

namespace IIDMultiItem.TwoPoint

/-- Proposition 3.5. For every choice of integer reserves with `θ_0 = 0` and `0 ≤ θ_d ≤ d`, the
auction is deterministic, feasible, DSIC and ex-post IR, with nonnegative payments. -/
theorem proposition_3_5 (n m : ℕ) (a b p : ℝ) (ha : 0 < a) (hab : a < b) (hp0 : 0 < p)
    (hp1 : p < 1) (θ : ℕ → ℤ) (hθ0 : θ 0 = 0)
    (hθ : ∀ d : ℕ, 1 ≤ d → d ≤ m → 0 ≤ θ d ∧ θ d ≤ (d : ℤ)) :
    (auction a b θ : Mechanism (Finset (Fin m)) n m).Deterministic ∧
    (auction a b θ : Mechanism (Finset (Fin m)) n m).Feasible ∧
    (auction a b θ : Mechanism (Finset (Fin m)) n m).DSIC_IR (twoPoint a b p m) ∧
    ∀ (S : Fin n → Finset (Fin m)) (i : Fin n),
      0 ≤ (auction a b θ : Mechanism (Finset (Fin m)) n m).s S i := by sorry

end IIDMultiItem.TwoPoint

