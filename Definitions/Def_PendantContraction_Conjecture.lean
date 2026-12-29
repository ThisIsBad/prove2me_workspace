import Mathlib
import Definitions.Def_GenTuranHard_Supplement_contractEdge
import Definitions.Def_PendantContraction_SubtreeOrder

set_option autoImplicit false

namespace PendantContraction

/-!
# Unicyclic graphs, paths, and the Cambie–Jooken–Wagner conjecture

Alexander M. Kramer, *Contracting a pendant edge can increase the mean subtree order*,
hexagon:2611.00151v2, Section 1, p. 1: "Cambie, Jooken and Wagner [1, Conj. 1.8] conjectured that
µ(G) − µ(G/e) ≥ 1/3 for every edge e of every connected graph G, with equality if and only if G is a
path."

**Formalization Note.**
* The paper uses "unicyclic" without a definition. The standard meaning is a connected graph with
  exactly one cycle; for a finite graph this is the same as connected with as many edges as vertices,
  which is the form used here.
* `G` is a path when it is isomorphic to Mathlib's `pathGraph n` (vertices `0, …, n−1`, consecutive
  ones adjacent), `n` its number of vertices.
* `G/e` for `e = uv` is the published `GenTuranHard.Supplement.contractEdge G u v`: the vertex `v` is
  removed and `u` becomes adjacent to every other neighbour of `u` or `v`; no loops or parallel edges
  arise.
* Graphs are finite, with vertex type in `Type`; every finite graph is isomorphic to such a graph.
-/

/-- A finite graph is **unicyclic**: connected, with as many edges as vertices. -/
def IsUnicyclic {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ G.edgeSet.ncard = Nat.card V

/-- `G` is a path: isomorphic to the path graph on its number of vertices. -/
def IsPathGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g SimpleGraph.pathGraph (Nat.card V))

/-- The **Cambie–Jooken–Wagner conjecture**: `μ(G) − μ(G/e) ≥ 1/3` for every edge `e` of every finite
connected graph `G`, with equality if and only if `G` is a path. -/
def CambieJookenWagnerConjecture : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.Connected → ∀ u v : V, G.Adj u v →
    1 / 3 ≤ meanOrder G - meanOrder (GenTuranHard.Supplement.contractEdge G u v) ∧
    (meanOrder G - meanOrder (GenTuranHard.Supplement.contractEdge G u v) = 1 / 3 ↔ IsPathGraph G)

end PendantContraction
