import Mathlib
import Definitions.Def_PairwiseRealize_Reserve

namespace PairwiseRealize

/-- **The reserve size (A.4), §A.2 p.12 (PDF p.13), corrected: the padding claim for `n ≥ 3`.**
K. Shi, H. Sun, *Robust Exact Realization of Pairwise Boolean Statistics*, STOC 2027 submission
(manuscript sha256 62090516…): "The reserve size is L = 6t + 8nt + 4 Σ_{R internal} k_R +
8 Σ_{R leaf} T_R = O(n² log(n + 1)). (A.4) For completeness, write D2 = (n choose 2). The forest has
D2 leaves and fewer than 2D2 nodes, and Σ_R d_R ≤ D2(1 + 2⌈log₂ n⌉),
Σ_{R root} ⌈√d_R⌉ ≤ (n/2)⌈log₂ n⌉ + n − 1. […] These bounds prove (A.4). The top padding ensures
L ≥ 4C0mℓ."

For the trees and budgets of §A.2 (`forest`, `reserveSize`):
1. `L = O(n² log(n + 1))`: there is `K` with `L ≤ K n² log(n + 1)` for every `n ≥ 1`;
2. for `n ≥ 2` the forest has fewer than `2 (n choose 2)` nodes;
3. for `n ≥ 1` the forest has `(n choose 2)` leaves, `Σ_R d_R ≤ (n choose 2)(1 + 2⌈log₂ n⌉)` and
   `Σ_{R root} ⌈√d_R⌉ ≤ (n/2)⌈log₂ n⌉ + n − 1`;
4. for `n ≥ 3`, `L ≥ 4 C0 m ℓ`.

**Formalization Note** Item 4 is false at `n = 2` as printed: the only split of `{1, 2}` gives the
root `{1} × {2}`, a leaf, which gets no padding, so `L = 6t + 16t + 48t = 70t = 5.6·10⁶` while
`4C0mℓ = 4·2⁴⁴·4·2 ≈ 5.6·10¹⁴`. It is stated for `n ≥ 3`. The node count of item 2 is false at `n = 1`
(the forest is empty and "fewer than `2·0`" fails), so it is stated for `n ≥ 2`; the leaf count and the
two sums hold for every `n ≥ 1` and are stated so. `ln` is the
natural logarithm (the base only changes `K`). -/
theorem eq_A_4_reserve_size :
    (∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → (reserveSize n : ℝ) ≤ K * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 1)) ∧
    (∀ n : ℕ, 2 ≤ n → (forest n).length < 2 * n.choose 2) ∧
    (∀ n : ℕ, 1 ≤ n →
      ((forest n).filter fun R => R.leaf).length = n.choose 2 ∧
      ((forest n).map Node.d).sum ≤ n.choose 2 * (1 + 2 * Nat.clog 2 n) ∧
      ((((forest n).filter fun R => R.root).map fun R => ceilSqrt R.d).sum : ℝ) ≤
        (n : ℝ) / 2 * (Nat.clog 2 n : ℝ) + n - 1) ∧
    ∀ n : ℕ, 3 ≤ n → 4 * C0 * mDim n * ell n ≤ reserveSize n := by sorry

end PairwiseRealize

