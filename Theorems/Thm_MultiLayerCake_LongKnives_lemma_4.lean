import Mathlib

namespace MultiLayerCake.LongKnives

/-- Lemma 4, p. 10, with the last bullet for `j ≠ j∗`: agents `0, …, N − 1` and the birthday vertex
`N` (so `n = N + 1`), a bipartite graph `E ⊆ [N] × [q]` with nonnegative weights `w`, supported on
`E`, with row sums `1` and column sums `a_j ≥ 0` (`Σ_j a_j = N`). Then for every `j∗` there is an
assignment `π : [N + 1] → [q]` with `π(N) = j∗`, every `i < N` sent to a neighbour, `|π⁻¹(j∗)| =
⌊a_{j∗}⌋ + 1`, and `|π⁻¹(j)| ∈ {⌊a_j⌋, ⌈a_j⌉}` for `j ≠ j∗`. -/
theorem lemma_4 {N q : ℕ} (a : Fin q → ℝ) (ha : ∀ j, 0 ≤ a j) (hsum : ∑ j, a j = N)
    (E : Set (Fin N × Fin q)) (w : Fin N → Fin q → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hwE : ∀ i j, (i, j) ∉ E → w i j = 0)
    (hrow : ∀ i, ∑ j, w i j = 1) (hcol : ∀ j, ∑ i, w i j = a j) (jStar : Fin q) :
    ∃ π : Fin (N + 1) → Fin q, π (Fin.last N) = jStar ∧ (∀ i : Fin N, (i, π i.castSucc) ∈ E) ∧
      (Finset.univ.filter (fun i => π i = jStar)).card = ⌊a jStar⌋₊ + 1 ∧
      ∀ j, j ≠ jStar → ((Finset.univ.filter (fun i => π i = j)).card = ⌊a j⌋₊ ∨
        (Finset.univ.filter (fun i => π i = j)).card = ⌈a j⌉₊) := by sorry

end MultiLayerCake.LongKnives

