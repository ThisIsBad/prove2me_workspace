import Mathlib
import Definitions.Def_ChvatalSankoff_Traceback
import Definitions.Def_ChvatalSankoff_MatchPairs

set_option autoImplicit false

namespace ChvatalSankoff

/-- **Lemma 2.3** (Tomar, Certified upper bounds for the Chvátal–Sankoff constant, hexagon:2611.00467v1, p. 3). Let `A, B ∈ Σ^n`, let `(i_1, j_1), …, (i_m, j_m)` with
`i_1 < ⋯ < i_m` be the cells at which the canonical traceback from `(n, n)` takes a diagonal step,
and put `(i_0, j_0) = (0, 0)`. Then:
* `m = L(n, n)`, and `L(i_k, j_k) = k` for each `k`;
* each `p_k = (A[i_{k-1}+1..i_k], B[j_{k-1}+1..j_k])` is a minimal match pair;
* `A[i] ≠ B[j]` for all `i > i_m`, `j > j_m`;
* `L(i_k, j_k - 1) = L(i_k - 1, j_k) = k - 1`;
* (2.2): if `p_k = T_{c,l}` with `l < 0`, then `L(i_{k-1} - 1, j) < L(i_{k-1}, j)` for
  `j_{k-1} < j < j_k` and `k ≥ 2`.

**Formalization Note.** `diagCells A B` lists the diagonal cells and `diagCell A B k` is
`(i_k, j_k)`, also for `k = 0`. The first conjunct says that the list is strictly increasing in the
first coordinate, which the paper builds into the notation. `L(i_k, j_k) = k` is stated for
`0 ≤ k ≤ m`. In every natural-number subtraction the minuend is at least `1`. -/
theorem lemma_2_3 (n : ℕ) (A B : List Bool) (hA : A.length = n) (hB : B.length = n) :
    (diagCells A B).Pairwise (fun c c' => c.1 < c'.1) ∧
    (diagCells A B).length = lcsTable A B n n ∧
    (∀ k ≤ (diagCells A B).length,
      lcsTable A B (diagCell A B k).1 (diagCell A B k).2 = k) ∧
    (∀ k, 1 ≤ k → k ≤ (diagCells A B).length → IsMinimalMatchPair (canonicalPair A B k)) ∧
    (∀ i j : ℕ, (diagCell A B (diagCells A B).length).1 < i → i ≤ n →
      (diagCell A B (diagCells A B).length).2 < j → j ≤ n → sym A i ≠ sym B j) ∧
    (∀ k, 1 ≤ k → k ≤ (diagCells A B).length →
      lcsTable A B (diagCell A B k).1 ((diagCell A B k).2 - 1) = k - 1 ∧
      lcsTable A B ((diagCell A B k).1 - 1) (diagCell A B k).2 = k - 1) ∧
    (∀ k, 2 ≤ k → k ≤ (diagCells A B).length →
      ∀ (c : Bool) (l : ℤ), l < 0 → canonicalPair A B k = matchPair c l →
        ∀ j : ℕ, (diagCell A B (k - 1)).2 < j → j < (diagCell A B k).2 →
          lcsTable A B ((diagCell A B (k - 1)).1 - 1) j < lcsTable A B (diagCell A B (k - 1)).1 j) := by sorry

end ChvatalSankoff

