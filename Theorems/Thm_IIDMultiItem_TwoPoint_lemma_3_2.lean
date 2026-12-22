import Mathlib
import Definitions.Def_IIDMultiItem_TwoPoint_Counts
import Definitions.Def_IIDMultiItem_TwoPoint_Auction

namespace IIDMultiItem.TwoPoint

/-- Lemma 3.2 (bundle prices), for any integer reserves `θ`. Fix buyer `i` and the others'
reports (the coordinates `ℓ ≠ i` of `S`), let buyer `i` report `Q ∪ T` with `Q ⊆ H`, `T ⊆ D`,
`r = |T|`. (1) If `r < Θ(Q)`, she receives `T` together with the items of `Q` that no buyer
ranked before her reports high, and pays `b` for each of them. (2) If `r ≥ Θ(Q)`, she receives
`D ∪ Q` and pays `a d + b |Q| + ∆ Θ(Q)`. Moreover `Θ(Q) ≤ Θ(Q') + |Q' \ Q|` for all
`Q, Q' ⊆ H` (3.5). -/
theorem lemma_3_2 {n m : ℕ} (a b : ℝ) (ha : 0 < a) (hab : a < b) (θ : ℕ → ℤ)
    (S : Fin n → Finset (Fin m)) (i : Fin n) :
    (∀ Q T : Finset (Fin m), Q ⊆ oppHigh S i → T ⊆ oppLow S i →
      let S' := Function.update S i (Q ∪ T)
      ((T.card : ℤ) < ThetaQ θ S i Q →
        alloc θ S' i = T ∪ (Q ∩ unclaimed S' i) ∧
        payment a b θ S' i = b * (alloc θ S' i).card) ∧
      (ThetaQ θ S i Q ≤ (T.card : ℤ) →
        alloc θ S' i = oppLow S i ∪ Q ∧
        payment a b θ S' i =
          a * (oppLow S i).card + b * Q.card + (b - a) * (ThetaQ θ S i Q : ℝ))) ∧
    ∀ Q Q' : Finset (Fin m), Q ⊆ oppHigh S i → Q' ⊆ oppHigh S i →
      ThetaQ θ S i Q ≤ ThetaQ θ S i Q' + ((Q' \ Q).card : ℤ) := by sorry

end IIDMultiItem.TwoPoint

