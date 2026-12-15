import Mathlib

namespace MinrankTW

/-- The entry constraints of graph minrank (Perles–Weinstein, *Efficient Algorithms for Minrank and Index Coding for Low-Treewidth Graphs*, STOC 2027 submission manuscript (sha256 32a91384…c57991), §1.2, p.5): `S_ii = {1}`, `S_ij = F_q`
when `ij ∈ E(G)`, and `S_ij = {0}` otherwise. Their completions are the normalized fitting
matrices of `G`, and their rank enumerator is `Z_G(z)`.

**Formalization Note** The choices of `M_ij` and `M_ji` are independent: `S_ij` and
`S_ji` are separate entries. Adjacency is decided classically. -/
noncomputable def graphConstraints (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (G : SimpleGraph (Fin n)) : Fin n → Fin n → Finset F := by
  classical
  exact fun i j => if i = j then {1} else if G.Adj i j then Finset.univ else {0}

end MinrankTW
