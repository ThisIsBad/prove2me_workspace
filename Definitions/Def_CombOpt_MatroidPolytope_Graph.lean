import Mathlib

namespace CombOpt.MatroidPolytope

/-- **A finite (multi)graph.**
Cook, Cunningham, Pulleyblank & Schrijver, *Combinatorial Optimization* (Wiley, 1998), §2.1, p. 9 (PDF p. 18): "An (undirected) graph G consists of disjoint finite sets V(G) of
nodes, and E(G) of edges, and a relation associating with each edge a pair of nodes, its ends.
… Two edges having the same ends are said to be parallel; an edge whose ends are the same is
called a loop".

The node set is the type `V`, the edge set the type `E` (finite where a statement needs it),
and `ends e` is the unordered pair of ends of the edge `e`.

**Formalization Note.** Parallel edges and loops (`ends e = s(v, v)`) are allowed; this is not
Mathlib's `SimpleGraph`. -/
structure Graph (V E : Type*) where
  /-- The unordered pair of ends of each edge. -/
  ends : E → Sym2 V

end CombOpt.MatroidPolytope
