import Mathlib

namespace MultiSelectPandora

/-- **`Σ top_k(S)`, the sum of the `k` largest elements of a multiset, padded by `k` zeros.** Beyhaghi–Han–Luqman manuscript,
§2.2, p.5 (PDF p.6): "the vector of the `k` largest elements of `S` together with `k` zeros, so that its entries are
nonnegative". -/
noncomputable def topSum (k : ℕ) (L : List ℝ) : ℝ :=
  (((L ++ List.replicate k 0).insertionSort (· ≥ ·)).take k).sum

end MultiSelectPandora
