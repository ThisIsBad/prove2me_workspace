import Mathlib
import Definitions.Def_QECDecodingHardness_AllThree_lattice_coordinates

set_option autoImplicit false

namespace ColourCodeMWD

open QECDecodingHardness.AllThree

/-! # The bulk dual lattice of the hexagonal (6.6.6) colour code

Walters–Turner, arXiv:2603.04234v1, Sections II–IV A, pp. 2–4.

The dual lattice of the infinite hexagonal colour code is the triangular lattice.
Its nodes (the checks) are the integer points `Point = ℤ × ℤ`; its faces (the data qubits,
i.e. the possible X-errors) are the elementary triangles `Triangle` of the published
coordinate layer: `(false, (u, v))` has vertices `(u, v), (u+1, v), (u, v+1)` and
`(true, (u, v))` has vertices `(u+1, v), (u, v+1), (u+1, v+1)`. Two nodes are joined in
the dual lattice iff they differ by `±(1,0)`, `±(0,1)` or `±(1,-1)`. There is no boundary:
every triangle meets three nodes. -/

/-- The colour of a node: `(u - v) mod 3` (`0` red, `1` green, `2` blue, p. 3). The three
nodes of every elementary triangle have the three different colours. -/
def nodeColour (p : Point) : ZMod 3 := ((p.1 - p.2 : ℤ) : ZMod 3)

/-- Adjacency in the dual lattice: the offset is one of the six unit vectors
`±(1,0), ±(0,1), ±(1,-1)` of the triangular lattice (p. 3). -/
def DualAdj (p q : Point) : Prop :=
  q - p = (1, 0) ∨ q - p = (-1, 0) ∨ q - p = (0, 1) ∨ q - p = (0, -1) ∨
    q - p = (1, -1) ∨ q - p = (-1, 1)

/-- The dual lattice graph (the triangular lattice) on the nodes `ℤ × ℤ`. -/
def dualGraph : SimpleGraph Point where
  Adj p q := DualAdj p q
  symm := ⟨by
    intro p q h
    unfold DualAdj at *
    have e : p - q = -(q - p) := by abel
    rcases h with h | h | h | h | h | h <;> simp [e, h]⟩
  loopless := ⟨by
    intro p h
    unfold DualAdj at h
    simp only [sub_self] at h
    rcases h with h | h | h | h | h | h <;> simp [Prod.ext_iff] at h⟩

/-- Distance in the dual lattice: the length of a shortest path in `dualGraph`
(the graph is connected, so this is the graph distance of the paper, p. 2). -/
noncomputable def dualDist (p q : Point) : ℕ := dualGraph.dist p q

/-- The diameter `D` of a syndrome: the maximum dual-lattice distance between two of its
nodes (p. 2); `0` for the empty syndrome. -/
noncomputable def diameter (S : Finset Point) : ℕ :=
  (S ×ˢ S).sup (fun pq => dualDist pq.1 pq.2)

/-- The number of triangles of `E` containing the node `p`. -/
def incidenceCount (E : Finset Triangle) (p : Point) : ℕ :=
  (E.filter (fun t => p ∈ triangleVertices t)).card

/-- The syndrome `∂E` of a finite error-set `E` (a finite set of X-errors, i.e. triangles):
the nodes (Z-checks) that lie in an odd number of triangles of `E`, the defects (p. 2). -/
def syndromeOf (E : Finset Triangle) : Finset Point :=
  (E.biUnion triangleVertices).filter (fun p => Odd (incidenceCount E p))

/-- `E` generates the syndrome `S` (p. 2). -/
def Generates (E : Finset Triangle) (S : Finset Point) : Prop := syndromeOf E = S

/-- A minimum weight decoding of `S`: an error-set generating `S` with the least number of
errors among all error-sets generating `S` (code-capacity X-noise, equal probabilities, p. 2). -/
def IsMinimumWeightDecoding (S : Finset Point) (E : Finset Triangle) : Prop :=
  Generates E S ∧ ∀ F : Finset Triangle, Generates F S → E.card ≤ F.card

/-- **Definition** (p. 3). A syndrome is separated if it contains no two defects at distance
one in the dual lattice graph. -/
def IsSeparated (S : Finset Point) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ¬ dualGraph.Adj p q

/-- **Definition** (p. 3). `E` is an exact cover of `S` if `|E| = |S|` and `E` generates `S`. -/
def IsExactCover (E : Finset Triangle) (S : Finset Point) : Prop :=
  E.card = S.card ∧ Generates E S

/-- Two errors of `E` are connected if they share a node of the dual lattice (p. 4). -/
def errorGraph (E : Finset Triangle) : SimpleGraph Triangle where
  Adj t t' := t ∈ E ∧ t' ∈ E ∧ t ≠ t' ∧ (triangleVertices t ∩ triangleVertices t').Nonempty
  symm := ⟨by
    intro t t' ⟨h1, h2, h3, h4⟩
    exact ⟨h2, h1, Ne.symm h3, by rwa [Finset.inter_comm]⟩⟩
  loopless := ⟨by
    intro t ⟨_, _, h, _⟩
    exact h rfl⟩

/-- An error component of `E` (p. 4): a connected component of `E` for the relation
"share a node", i.e. the set of errors of `E` reachable from some error `t ∈ E`. -/
def IsErrorComponent (E C : Finset Triangle) : Prop :=
  ∃ t ∈ E, ∀ t' : Triangle, t' ∈ C ↔ (t' ∈ E ∧ (errorGraph E).Reachable t t')

/-- The number of nodes of colour `c` in a syndrome `S`. -/
def colourCount (S : Finset Point) (c : ZMod 3) : ℕ :=
  (S.filter (fun p => nodeColour p = c)).card

end ColourCodeMWD
