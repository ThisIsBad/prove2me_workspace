import Mathlib

namespace MinrankTW

/-- A matrix `M ∈ F^{n×n}` **fits** the graph `G` on `[n]` (Perles–Weinstein, *Efficient Algorithms for Minrank and Index Coding for Low-Treewidth Graphs*, STOC 2027 submission manuscript (sha256 32a91384…c57991), §1, p.2):
`M_ii ≠ 0` for every `i`, and `M_ij = 0` whenever `i ≠ j` and `ij ∉ E(G)`.

**Formalization Note** The vertex set `[n]` is `Fin n`. `M` need not be symmetric (p.2):
the entries `M_ij` and `M_ji` of an edge are unconstrained and independent. -/
def Fits {F : Type*} [Field F] {n : ℕ} (G : SimpleGraph (Fin n)) (M : Matrix (Fin n) (Fin n) F) :
    Prop :=
  (∀ i, M i i ≠ 0) ∧ ∀ i j, i ≠ j → ¬ G.Adj i j → M i j = 0

end MinrankTW
