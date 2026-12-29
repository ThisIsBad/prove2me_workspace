import Mathlib
import Definitions.Def_PendantContraction_SubtreeOrder
import Definitions.Def_PendantContraction_Construction

set_option autoImplicit false

namespace PendantContraction

/-!
# Paths of a cycle: arc lengths, `Q_X`, `S_X` and `U`

Alexander M. Kramer, *Contracting a pendant edge can increase the mean subtree order*,
hexagon:2611.00151v2. Lemma 2.1, p. 1: "Let M be a set of j ≥ 1 vertices of the cycle C_m, and let
d_1, …, d_j be the numbers of edges on the arcs of C_m between consecutive vertices of M (so d_1 = m if
j = 1)." Section 2, p. 2: "For a set X of cycle vertices, let Q_X and S_X be the number and total
order of cycle paths containing X. Let U = {0, 2t}."

**Formalization Note.**
* The arcs of `C_m` determined by `M` are indexed by their starting vertices `a ∈ M`: the arc from `a`
  runs in the direction of increasing labels to the next vertex of `M`. Its number of edges is the
  least `d ≥ 1` such that the vertex `d` steps after `a` lies in `M`. After `m` steps one is back at
  `a`, so this minimum exists for `a ∈ M`, is at most `m`, and equals `m` when `M = {a}`.
* The cycle paths of `H_t` are the subtrees of the cycle `C_{8t}` (Lemma 2.1: "The subtrees of C_m are
  its paths").
-/

/-- The number of edges on the arc of `C_m` from `a ∈ M` to the next vertex of `M` in cyclic order. -/
noncomputable def arcLength {m : ℕ} (M : Finset (Fin m)) (a : Fin m) : ℕ :=
  sInf {d : ℕ | 1 ≤ d ∧ ∃ b ∈ M, b.val = (a.val + d) % m}

/-- `S` is a **path** of `G`: the subgraph formed by the vertices and edges of a walk of `G` that
repeats no vertex. A single vertex is a path. -/
def IsPathSubgraph {V : Type*} {G : SimpleGraph V} (S : G.Subgraph) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ S = p.toSubgraph

/-- `Q_X`: the number of cycle paths of `H_t` containing the set `X` of cycle vertices. -/
noncomputable def Q (t : ℕ+) (X : Finset (Fin (8 * (t : ℕ)))) : ℕ :=
  numSubtreesContaining (SimpleGraph.cycleGraph (8 * (t : ℕ))) (X : Set (Fin (8 * (t : ℕ))))

/-- `S_X`: the total order of the cycle paths of `H_t` containing the set `X` of cycle vertices. -/
noncomputable def S (t : ℕ+) (X : Finset (Fin (8 * (t : ℕ)))) : ℕ :=
  totalOrderContaining (SimpleGraph.cycleGraph (8 * (t : ℕ))) (X : Set (Fin (8 * (t : ℕ))))

/-- `U = {0, 2t}`: the set of attachment vertices. -/
def U (t : ℕ+) : Finset (Fin (8 * (t : ℕ))) := {attachVertex t 0, attachVertex t 1}

end PendantContraction
