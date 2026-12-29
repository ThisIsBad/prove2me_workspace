import Mathlib

set_option autoImplicit false

namespace PendantContraction

/-!
# The graphs `H_t` and `G_t`

Alexander M. Kramer, *Contracting a pendant edge can increase the mean subtree order*,
hexagon:2611.00151v2, Section 1, p. 1: "For an integer t ≥ 1, let H_t be the graph obtained from the
cycle labelled 0, 1, …, 8t−1 in cyclic order by joining one end of a path on t new vertices to
vertex 0, and one end of another such path to vertex 2t. We call 0 and 2t the attachment vertices and
the two paths the attached paths. Let v be the vertex t, and let G_t be obtained from H_t by adding a
new vertex w adjacent to v."

**Formalization Note.**
* The integer `t ≥ 1` is a positive natural number `t : ℕ+`.
* The vertices of `H_t` are `Sum.inl i` for the cycle vertex `i ∈ {0, …, 8t−1}` and `Sum.inr (k, j)`
  for the vertex number `j ∈ {0, …, t−1}` of the attached path number `k ∈ {0, 1}`. Vertex `j = 0`
  is the end joined to the cycle. Path `0` is attached at `0`, path `1` at `2t`.
* The cycle is Mathlib's `SimpleGraph.cycleGraph (8 * t)`, whose edges join `i` and `i + 1` modulo
  `8t`; here `8t ≥ 8`, so it is a genuine cycle.
* The vertices of `G_t` are `some x` for a vertex `x` of `H_t`, and the new vertex `w = none`.
-/

/-- The cycle vertex with label `t`. -/
def cycleVertexT (t : ℕ+) : Fin (8 * (t : ℕ)) := ⟨t, by have := t.pos; omega⟩

/-- The attachment vertices, as cycle vertices: `0` for path `0` and `2t` for path `1`. -/
def attachVertex (t : ℕ+) (k : Fin 2) : Fin (8 * (t : ℕ)) :=
  if k = 0 then ⟨0, by have := t.pos; omega⟩ else ⟨2 * t, by have := t.pos; omega⟩

/-- The vertices of `H_t`: the `8t` cycle vertices and `t` vertices on each of two attached paths. -/
abbrev HVertex (t : ℕ+) : Type := Fin (8 * (t : ℕ)) ⊕ (Fin 2 × Fin (t : ℕ))

/-- Adjacency of `H_t`: cycle edges, edges between consecutive vertices of the same attached path, and
the edge joining the first vertex of path `k` to its attachment vertex. -/
def HAdj (t : ℕ+) : HVertex t → HVertex t → Prop
  | Sum.inl a, Sum.inl b => (SimpleGraph.cycleGraph (8 * (t : ℕ))).Adj a b
  | Sum.inr (k, i), Sum.inr (l, j) => k = l ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
  | Sum.inl a, Sum.inr (k, i) => a = attachVertex t k ∧ i.val = 0
  | Sum.inr (k, i), Sum.inl a => a = attachVertex t k ∧ i.val = 0

/-- The graph `H_t`. -/
def H (t : ℕ+) : SimpleGraph (HVertex t) where
  Adj := HAdj t
  symm := ⟨by
    rintro (a | ⟨k, i⟩) (b | ⟨l, j⟩) h
    · exact (SimpleGraph.cycleGraph _).adj_symm h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (a | ⟨k, i⟩) h
    · exact (SimpleGraph.cycleGraph _).loopless.irrefl a h
    · rcases h.2 with h | h <;> omega⟩

/-- The graph obtained from `G` by adding one new vertex `none`, adjacent only to `v`. -/
def addLeaf {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph (Option V) where
  Adj
    | some a, some b => G.Adj a b
    | some a, none => a = v
    | none, some b => b = v
    | none, none => False
  symm := ⟨by
    rintro (_ | a) (_ | b) h
    · exact h
    · exact h
    · exact h
    · exact G.adj_symm h⟩
  loopless := ⟨by
    rintro (_ | a) h
    · exact h
    · exact G.loopless.irrefl a h⟩

/-- The vertices of `G_t`: those of `H_t` and one new vertex. -/
abbrev GVertex (t : ℕ+) : Type := Option (HVertex t)

/-- The vertex `v` of `H_t`: the cycle vertex with label `t`. -/
def vH (t : ℕ+) : HVertex t := Sum.inl (cycleVertexT t)

/-- The graph `G_t`: `H_t` with a new vertex adjacent only to `v`. -/
def G (t : ℕ+) : SimpleGraph (GVertex t) := addLeaf (H t) (vH t)

/-- The vertex `v`, seen in `G_t`. -/
def vG (t : ℕ+) : GVertex t := some (vH t)

/-- The new vertex `w` of `G_t`. -/
def wG (t : ℕ+) : GVertex t := none

/-- The inclusion of `H_t` in `G_t`, as a graph homomorphism. -/
def inclusion (t : ℕ+) : H t →g G t where
  toFun := some
  map_rel' h := h

end PendantContraction
