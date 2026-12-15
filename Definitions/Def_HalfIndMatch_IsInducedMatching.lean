import Mathlib

open scoped Classical

namespace HalfIndMatch

/-- The endpoint set `V(M)` of a set `M` of unordered pairs of vertices of `Fin n`: the vertices
that lie in some pair of `M`.

Source: Dhawan, Kızıldağ, Maitra, Mao, Wee, *Half-Optimal Induced Matchings in Random Graphs:
Online and Low-Degree Algorithms*, arXiv:2610.40369 (held version, sha256 a1b329a1…), notation
`V(M)` of §2.1, p.9 (PDF p.11).

**Formalization Note** Vertices are `Fin n`, the paper's `[n] = {1, …, n}` shifted to 0-based. -/
noncomputable def vset {n : ℕ} (M : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter fun v => ∃ e ∈ M, v ∈ e

/-- An **induced matching** (strong matching) of a graph `G` on `Fin n`: a set `M` of edges of `G`
that are pairwise vertex-disjoint and such that no edge of `G` joins an endpoint of one edge of
`M` to an endpoint of another edge of `M`. Equivalently, the endpoints of `M` span no edges of
`G` other than those of `M`. The size of `M` is its number of edges, `M.card`.

Source: arXiv:2610.40369 (held version, sha256 a1b329a1…), §1, p.1 (PDF p.3): "an induced
matching (also known as a strong matching) is a collection of vertex-disjoint edges whose
endpoints span no other edges"; "the size of a matching is its number of edges".

**Formalization Note** An edge is an unordered pair `Sym2 (Fin n)` lying in `G.edgeSet` (so it is
never a loop). For distinct `e f ∈ M` and endpoints `u ∈ e`, `v ∈ f` the definition requires
`u ≠ v` (vertex-disjointness) and `¬ G.Adj u v` (no edge between the two edges). -/
def IsInducedMatching {n : ℕ} (G : SimpleGraph (Fin n)) (M : Finset (Sym2 (Fin n))) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
    ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ u ∈ e, ∀ v ∈ f, u ≠ v ∧ ¬ G.Adj u v

/-- A **maximal induced matching** of `G`: an induced matching `M` such that no further edge of
`G` can be added to `M` while preserving the induced matching property.

Source: arXiv:2610.40369 (held version, sha256 a1b329a1…), §1.2, p.5 (PDF p.7): "an induced
matching is maximal if no further edge can be added while preserving the induced matching
property"; §2.1, p.9 (PDF p.11). -/
def IsMaximalInducedMatching {n : ℕ} (G : SimpleGraph (Fin n)) (M : Finset (Sym2 (Fin n))) :
    Prop :=
  IsInducedMatching G M ∧ ∀ e ∈ G.edgeSet, e ∉ M → ¬ IsInducedMatching G (insert e M)

end HalfIndMatch
