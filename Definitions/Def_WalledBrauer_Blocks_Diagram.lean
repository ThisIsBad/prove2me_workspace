import Mathlib

namespace WalledBrauer.Blocks

/-- The `2n` nodes of a Brauer diagram on `n` strands: `Sum.inl i` is the northern node `i`,
`Sum.inr i` the southern node `i` (`i : Fin n`, numbered `0, …, n-1` from left to right). -/
abbrev Node (n : ℕ) := Fin n ⊕ Fin n

/-- A map `f` on the nodes is a Brauer diagram (a partition of the `2n` nodes into pairs) when
it is a fixed-point-free involution: `x` is joined to `f x`. -/
def IsBrauerDiagram {n : ℕ} (f : Node n → Node n) : Prop :=
  ∀ x, f (f x) = x ∧ f x ≠ x

/-- Brauer diagrams on `n` strands (p. 3). -/
def BrauerDiagram (n : ℕ) := {f : Node n → Node n // IsBrauerDiagram f}

/-- The identity diagram: northern node `i` joined to southern node `i`. -/
def BrauerDiagram.one (n : ℕ) : BrauerDiagram n :=
  ⟨Sum.swap, fun x => ⟨Sum.swap_swap x, by cases x <;> simp⟩⟩

/-- Stacking `A` over `B` uses three rows of `n` vertices, `(0, i)` (top), `(1, i)` (middle),
`(2, i)` (bottom). The nodes of `A` sit on rows 0 (north) and 1 (south). -/
def embTop {n : ℕ} : Node n → Fin 3 × Fin n
  | Sum.inl i => (0, i)
  | Sum.inr i => (1, i)

/-- The nodes of `B` sit on rows 1 (north) and 2 (south): the southern nodes of `A` are
identified with the northern nodes of `B`. -/
def embBot {n : ℕ} : Node n → Fin 3 × Fin n
  | Sum.inl i => (1, i)
  | Sum.inr i => (2, i)

/-- The outer nodes of the product: the northern nodes of `A` (row 0) and the southern nodes of
`B` (row 2). -/
def embOuter {n : ℕ} : Node n → Fin 3 × Fin n
  | Sum.inl i => (0, i)
  | Sum.inr i => (2, i)

/-- The graph obtained by stacking `A` over `B`: an edge for every pair of `A` (between rows 0
and 1) and for every pair of `B` (between rows 1 and 2). -/
def stackGraph {n : ℕ} (A B : Node n → Node n) : SimpleGraph (Fin 3 × Fin n) :=
  SimpleGraph.fromRel fun u v =>
    (∃ x, u = embTop x ∧ v = embTop (A x)) ∨ (∃ x, u = embBot x ∧ v = embBot (B x))

open scoped Classical in
/-- The pairing of the outer nodes read off the stacked graph: `x` is joined to the other outer
node in its connected component (for Brauer diagrams this node exists and is unique; the
fallback `x` is never used). -/
noncomputable def rawComp {n : ℕ} (A B : Node n → Node n) (x : Node n) : Node n :=
  if h : ∃ y, y ≠ x ∧ (stackGraph A B).Reachable (embOuter x) (embOuter y) then
    Classical.choose h
  else x

/-- The number `t` of closed loops formed when `A` is stacked over `B`: the connected components
of the stacked graph containing no outer node (all their vertices lie in the middle row). -/
noncomputable def loops {n : ℕ} (A B : Node n → Node n) : ℕ :=
  Nat.card {c : (stackGraph A B).ConnectedComponent //
    ∀ v, (stackGraph A B).connectedComponentMk v = c → v.1 = 1}

open scoped Classical in
/-- The diagram `C` of the product `AB = δ^t C` (p. 3). The read-off pairing of two Brauer
diagrams is always a Brauer diagram; the fallback `A` is never used. -/
noncomputable def BrauerDiagram.comp {n : ℕ} (A B : BrauerDiagram n) : BrauerDiagram n :=
  if h : IsBrauerDiagram (rawComp A.1 B.1) then ⟨rawComp A.1 B.1, h⟩ else A

end WalledBrauer.Blocks
