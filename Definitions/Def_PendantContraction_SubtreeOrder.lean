import Mathlib

set_option autoImplicit false

namespace PendantContraction

/-!
# Subtrees of a graph, their number, total order and mean order

Alexander M. Kramer, *Contracting a pendant edge can increase the mean subtree order*,
hexagon:2611.00151v2, Section 1, p. 1: "A subtree of a graph G is a subgraph of G that is a tree, not
necessarily induced (single vertices included). Let N(G) be the number of subtrees of G and R(G) the
total order of all subtrees of G, that is, the sum of their orders (numbers of vertices). The mean
subtree order of G is µ(G) = R(G)/N(G), and the local mean µ(G, v) at a vertex v is the average order
of the subtrees containing v."

**Formalization Note.**
* A subgraph is Mathlib's `SimpleGraph.Subgraph`: a vertex set together with an edge set. Two
  subtrees with the same vertices and different edges are different.
* `SimpleGraph.IsTree` is connected and acyclic, and connected includes nonempty, so a single vertex
  is a subtree and the empty subgraph is not.
* The paper considers finite graphs. On a finite vertex type there are finitely many subgraphs, so
  `Set.ncard` and the finite sum `∑ᶠ` are the actual cardinality and sum. (On an infinite set of
  subtrees both would be `0`; they are never used there.)
* Means are quotients in `ℚ`.
-/

variable {V : Type*}

/-- `S` is a **subtree** of `G`: a subgraph of `G`, not necessarily induced, that is a tree. -/
def IsSubtree {G : SimpleGraph V} (S : G.Subgraph) : Prop := S.coe.IsTree

/-- `N(G)`: the number of subtrees of `G`. -/
noncomputable def numSubtrees (G : SimpleGraph V) : ℕ :=
  {S : G.Subgraph | IsSubtree S}.ncard

/-- `R(G)`: the total order of the subtrees of `G`, the sum of their numbers of vertices. -/
noncomputable def totalOrder (G : SimpleGraph V) : ℕ :=
  ∑ᶠ S ∈ {S : G.Subgraph | IsSubtree S}, S.verts.ncard

/-- `μ(G) = R(G) / N(G)`: the mean subtree order of `G`. -/
noncomputable def meanOrder (G : SimpleGraph V) : ℚ :=
  (totalOrder G : ℚ) / (numSubtrees G : ℚ)

/-- The number of subtrees of `G` whose vertex set contains the set `X`. -/
noncomputable def numSubtreesContaining (G : SimpleGraph V) (X : Set V) : ℕ :=
  {S : G.Subgraph | IsSubtree S ∧ X ⊆ S.verts}.ncard

/-- The total order of the subtrees of `G` whose vertex set contains the set `X`. -/
noncomputable def totalOrderContaining (G : SimpleGraph V) (X : Set V) : ℕ :=
  ∑ᶠ S ∈ {S : G.Subgraph | IsSubtree S ∧ X ⊆ S.verts}, S.verts.ncard

/-- `μ(G, v)`: the local mean at `v`, the average order of the subtrees of `G` containing `v`. -/
noncomputable def localMean (G : SimpleGraph V) (v : V) : ℚ :=
  (totalOrderContaining G {v} : ℚ) / (numSubtreesContaining G {v} : ℚ)

end PendantContraction
