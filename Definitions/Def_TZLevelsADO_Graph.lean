import Mathlib

namespace TZLevelsADO

/-!
# Weighted undirected graphs, walks and distances

S. Chechik, A. Kadria, G. Lifshitz, L. Roditty, *Reading between the levels: new tools for the
Thorup–Zwick hierarchy and their applications*, arXiv:2611.01297 (held file sha256 dfeca900…),
§2 "Preliminaries", pp.6–7 (PDF pp.7–8): "Let G = (V, E) be an undirected graph with n = |V| vertices
and m = |E| edges. … weighted graphs with positive real edge weights. … Each edge {x, y} ∈ E has two
orientations, (x, y) and (y, x), and we refer to them as oriented edges. We assume that G is connected,
so all distances are finite. … The distance d(u, v) between u and v is the length of a shortest path
between u and v. Let P(u, v) be a shortest path between u and v."

**Formalization Note.**
* **Edge list.** A graph is an edge list on the vertex set `Fin n`: edge `e : Fin m` joins `src e` and
  `dst e` and has weight `wt e`. Parallel edges and loops are allowed, which is more general than the
  page's `G = (V, E)`; a loop never shortens a walk and a parallel edge only adds walks.
* **Oriented edges.** An oriented edge is a pair `(e, o)`: `o = false` is the orientation
  `(src e, dst e)`, `o = true` the orientation `(dst e, src e)`.
* **Walks.** A walk from `u` to `v` is a list of oriented edges, each starting where the previous one
  ends. With positive weights a shortest walk repeats no vertex, so shortest walks are the page's
  shortest paths.
* **Distance.** `dist G u v` is the infimum of the lengths of the walks from `u` to `v`. Under the
  standing assumptions (`PosWeights`, `Connected`) the set of lengths is nonempty and bounded below by
  `0`, and the infimum is attained, so `dist` is the page's `d(u, v)`. The junk value `sInf ∅ = 0` only
  occurs for disconnected graphs, which every statement excludes.
* **Connected** includes `0 < n`: a connected graph has a vertex.
-/

/-- §2, p.6: an undirected (multi)graph on `Fin n` given as an edge list with real weights. -/
structure Graph where
  /-- the number of vertices -/
  n : ℕ
  /-- the number of edges -/
  m : ℕ
  /-- one endpoint of each edge -/
  src : Fin m → Fin n
  /-- the other endpoint of each edge -/
  dst : Fin m → Fin n
  /-- the weight `ℓ` of each edge -/
  wt : Fin m → ℝ

/-- §2, p.6: positive real edge weights. -/
def Graph.PosWeights (G : Graph) : Prop := ∀ e, 0 < G.wt e

/-- The tail of an oriented edge `(e, o)`: `src e` for `o = false`, `dst e` for `o = true`. -/
def Graph.tail (G : Graph) (s : Fin G.m × Bool) : Fin G.n :=
  if s.2 then G.dst s.1 else G.src s.1

/-- The head of an oriented edge `(e, o)`: `dst e` for `o = false`, `src e` for `o = true`. -/
def Graph.head (G : Graph) (s : Fin G.m × Bool) : Fin G.n :=
  if s.2 then G.src s.1 else G.dst s.1

/-- `IsWalk G u v W`: the list `W` of oriented edges is a walk from `u` to `v`. -/
def IsWalk (G : Graph) : Fin G.n → Fin G.n → List (Fin G.m × Bool) → Prop
  | u, v, [] => u = v
  | u, v, s :: W => G.tail s = u ∧ IsWalk G (G.head s) v W

/-- The length of a walk: the sum of the weights of its edges. -/
def walkLen (G : Graph) (W : List (Fin G.m × Bool)) : ℝ :=
  (W.map fun s => G.wt s.1).sum

/-- §2, p.6: `G` is connected (and has a vertex): every two vertices are joined by a walk. -/
def Graph.Connected (G : Graph) : Prop :=
  0 < G.n ∧ ∀ u v : Fin G.n, ∃ W, IsWalk G u v W

/-- §2, p.6: the distance `d(u, v)`, the least length of a walk from `u` to `v`. -/
noncomputable def dist (G : Graph) (u v : Fin G.n) : ℝ :=
  sInf {c : ℝ | ∃ W, IsWalk G u v W ∧ walkLen G W = c}

/-- §2, p.7: `W` is a shortest path `P(u, v)`: a walk from `u` to `v` of length `d(u, v)`. -/
def IsShortestWalk (G : Graph) (u v : Fin G.n) (W : List (Fin G.m × Bool)) : Prop :=
  IsWalk G u v W ∧ walkLen G W = dist G u v

end TZLevelsADO
