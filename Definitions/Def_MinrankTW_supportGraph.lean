import Mathlib

namespace MinrankTW

/-- The **bipartite support graph** of the entry constraints `S` (Perles–Weinstein, *Efficient Algorithms for Minrank and Index Coding for Low-Treewidth Graphs*, STOC 2027 submission manuscript (sha256 32a91384…c57991), §1.2, p.5):
vertices `{r_1, …, r_m} ∪̇ {c_1, …, c_n}` and edges `{r_i c_j : S_ij ∖ {0} ≠ ∅}`.

**Formalization Note** Row vertex `r_i` is `Sum.inl i` and column vertex `c_j` is
`Sum.inr j`. An edge `r_i c_j` is present exactly when `S_ij` contains a nonzero element (a
fixed nonzero entry is an edge, `S_ij = {0}` is not). There are no row–row or column–column
edges; `SimpleGraph.fromRel` symmetrizes the relation. -/
def supportGraph {F : Type*} [Zero F] {m n : ℕ} (S : Fin m → Fin n → Finset F) :
    SimpleGraph (Fin m ⊕ Fin n) :=
  SimpleGraph.fromRel fun u v => ∃ i j, u = Sum.inl i ∧ v = Sum.inr j ∧ ∃ a ∈ S i j, a ≠ 0

end MinrankTW
