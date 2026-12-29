import Mathlib

namespace CriticalEdges

/-!
# Edge labelings of a complete graph, birth labels and critical edges

Pongrácz, *Critical edges in labelled complete graphs*, hexagon:2611.00254v1, Section 1.1, p. 3.

**Formalization Note.** The complete graph on the vertex type `V` is Mathlib's `⊤ : SimpleGraph V`;
an edge labeling is Mathlib's `SimpleGraph.TopEdgeLabeling V (LabelSet ℓ)`, a function on the edges
of `⊤` with values in `{1, …, ℓ}`. A matching is a `SimpleGraph.Subgraph` of `⊤` satisfying
`IsMatching`; its size is the number of its edges.
-/

/-- The label set `{1, …, ℓ}` (p. 3). -/
abbrev LabelSet (ℓ : ℕ) : Type := {t : ℕ // 1 ≤ t ∧ t ≤ ℓ}

variable {V : Type*} {ℓ : ℕ}

open Classical in
/-- The birth label `b_𝓜(v)` (p. 3): the label of the matching edge at `v`, and `0` if `v` is
uncovered. For a matching the partner of `v` is unique, so the choice below is no choice
(`birthLabel_of_adj`). -/
noncomputable def birthLabel (lab : SimpleGraph.TopEdgeLabeling V (LabelSet ℓ))
    (𝓜 : (⊤ : SimpleGraph V).Subgraph) (v : V) : ℕ :=
  if h : ∃ w, 𝓜.Adj v w then (lab ⟨s(v, h.choose), 𝓜.adj_sub h.choose_spec⟩ : ℕ) else 0

/-- The critical edges of `𝓜` (p. 3): edges `uv` with `lab(uv) < max {b(u), b(v)}`, that is, whose
label is smaller than the birth label of at least one endpoint. Edges between a covered and an
uncovered vertex (outward critical edges) are included. -/
def criticalEdges (lab : SimpleGraph.TopEdgeLabeling V (LabelSet ℓ))
    (𝓜 : (⊤ : SimpleGraph V).Subgraph) : Set (⊤ : SimpleGraph V).edgeSet :=
  {e | ∃ v ∈ (e : Sym2 V), (lab e : ℕ) < birthLabel lab 𝓜 v}

/-- `C_lab(𝓜)` (p. 3): the number of critical edges, each unordered edge counted once. -/
noncomputable def criticalCount (lab : SimpleGraph.TopEdgeLabeling V (LabelSet ℓ))
    (𝓜 : (⊤ : SimpleGraph V).Subgraph) : ℕ :=
  (criticalEdges lab 𝓜).ncard

/-- `min_{|𝓜| = M} C_lab(𝓜)`: the least number of critical edges over the matchings with exactly
`M` edges. On a finite `V` with at least `2 M` vertices such matchings exist and the infimum in `ℕ`
is a minimum. -/
noncomputable def minCritical (lab : SimpleGraph.TopEdgeLabeling V (LabelSet ℓ)) (M : ℕ) : ℕ :=
  sInf {c | ∃ 𝓜 : (⊤ : SimpleGraph V).Subgraph,
    𝓜.IsMatching ∧ 𝓜.edgeSet.ncard = M ∧ criticalCount lab 𝓜 = c}

/-- `min_{𝓜 perfect} C_lab(𝓜)`: the least number of critical edges over the perfect matchings. On a
finite `V` with an even number of vertices perfect matchings exist and the infimum in `ℕ` is a
minimum. -/
noncomputable def minCriticalPerfect (lab : SimpleGraph.TopEdgeLabeling V (LabelSet ℓ)) : ℕ :=
  sInf {c | ∃ 𝓜 : (⊤ : SimpleGraph V).Subgraph,
    𝓜.IsPerfectMatching ∧ criticalCount lab 𝓜 = c}

/-- In a matching, the birth label of a covered vertex is the label of its matching edge. -/
theorem birthLabel_of_adj (lab : SimpleGraph.TopEdgeLabeling V (LabelSet ℓ))
    {𝓜 : (⊤ : SimpleGraph V).Subgraph} (h𝓜 : 𝓜.IsMatching) {v w : V} (h : 𝓜.Adj v w) :
    birthLabel lab 𝓜 v = (lab ⟨s(v, w), 𝓜.adj_sub h⟩ : ℕ) := by
  have hex : ∃ w, 𝓜.Adj v w := ⟨w, h⟩
  have hw : hex.choose = w := (h𝓜 h.fst_mem).unique hex.choose_spec h
  unfold birthLabel
  rw [dif_pos hex]
  simp only [hw]

/-- The birth label of an uncovered vertex is `0`. -/
theorem birthLabel_of_uncovered (lab : SimpleGraph.TopEdgeLabeling V (LabelSet ℓ))
    {𝓜 : (⊤ : SimpleGraph V).Subgraph} {v : V} (h : ∀ w, ¬ 𝓜.Adj v w) :
    birthLabel lab 𝓜 v = 0 := by
  unfold birthLabel
  rw [dif_neg (by simpa using h)]

/-- The printed form of criticality: `uv` is critical iff `lab(uv) < max {b(u), b(v)}`. -/
theorem mem_criticalEdges_iff (lab : SimpleGraph.TopEdgeLabeling V (LabelSet ℓ))
    (𝓜 : (⊤ : SimpleGraph V).Subgraph) {u v : V} (h : (⊤ : SimpleGraph V).Adj u v) :
    (⟨s(u, v), h⟩ : (⊤ : SimpleGraph V).edgeSet) ∈ criticalEdges lab 𝓜 ↔
      (lab ⟨s(u, v), h⟩ : ℕ) < max (birthLabel lab 𝓜 u) (birthLabel lab 𝓜 v) := by
  simp [criticalEdges]

end CriticalEdges
