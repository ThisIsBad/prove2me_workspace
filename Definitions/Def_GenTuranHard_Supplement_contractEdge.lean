import Mathlib

set_option autoImplicit false

namespace GenTuranHard

namespace Supplement

/-- The **edge contraction** `T/e` of the edge `e = uv` of `T` (Chen, He, Li, Ma, Xie, *NP-hardness of
additive approximation for generalized Turán problems*, arXiv:2610.16358, sha256 dc85633a…, §5, p.22):
"`T/e` [is] the graph obtained from `T` by contracting the edge `e`, that is, deleting the edge `e` and
replacing vertices `u` and `v` by a single vertex adjacent precisely to the vertices which were adjacent
to either `u` or `v` in `T`."

The vertex set is `V(T) \ {v}`, and the vertex `u` plays the role of the merged vertex. Two vertices
`a ≠ b` of `V(T) \ {v}` are adjacent iff they are adjacent in `T`, or one of them is the merged vertex
`u` and the other is a neighbour of `v` in `T`. Hence the merged vertex is adjacent exactly to
`(N_T(u) ∪ N_T(v)) \ {u, v}`, all other adjacencies of `T − {u, v}` are kept, and the result is simple
(no loop, no parallel edge).

**Formalization Note** The source's vertex set `(V(T) \ {u, v}) ∪ {new vertex}` is encoded as
`{w // w ≠ v}`, with `u` standing for the new vertex; the two graphs are isomorphic, and only
isomorphism-invariant quantities (the chromatic number) are used. The definition is meant for an edge
`uv` of `T` (`T.Adj u v`, so `u ≠ v`); it is total in `u, v`. -/
def contractEdge {W : Type} (T : SimpleGraph W) (u v : W) : SimpleGraph {w : W // w ≠ v} where
  Adj a b := a ≠ b ∧
    (T.Adj a.1 b.1 ∨ (a.1 = u ∧ T.Adj v b.1) ∨ (b.1 = u ∧ T.Adj v a.1))
  symm := ⟨fun a b h => ⟨h.1.symm, by
    rcases h.2 with h2 | h2 | h2
    · exact Or.inl (T.adj_symm h2)
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h2)⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

end Supplement

end GenTuranHard
