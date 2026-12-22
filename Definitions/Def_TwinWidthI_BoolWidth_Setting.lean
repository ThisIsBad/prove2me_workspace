import Mathlib

namespace TwinWidthI.BoolWidth

open Finset

/-! ### Graph twin-width in partition form (pp. 3:11–3:12, p. 3:32) -/

/-- p. 3:17 "contraction of P and P′", p. 3:32: merging two distinct parts `X`, `Y` of `P`
gives `Q`. -/
def IsMergeStep {α : Type*} [DecidableEq α] {s : Finset α} (P Q : Finpartition s) : Prop :=
  ∃ X ∈ P.parts, ∃ Y ∈ P.parts, X ≠ Y ∧ Q.parts = insert (X ∪ Y) ((P.parts.erase X).erase Y)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- p. 3:12, p. 3:32: two vertex sets are homogeneous in `G` if all pairs or no pairs are
edges. -/
def Homogeneous (G : SimpleGraph V) (X Y : Finset V) : Prop :=
  (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) ∨ (∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y)

open Classical in
/-- p. 3:32: `P` is a d-partition: every part is non-homogeneous to at most `d` other parts
(the red graph `G_P` has maximum degree at most `d`). -/
def IsDPartition (G : SimpleGraph V) (P : Finpartition (univ : Finset V)) (d : ℕ) : Prop :=
  ∀ X ∈ P.parts, #{Y ∈ P.parts | Y ≠ X ∧ ¬ Homogeneous G X Y} ≤ d

/-- pp. 3:12, 3:32: `G` has twin-width at most `d`: a sequence of d-partitions from the
partition into singletons (`⊥`) to a partition with at most one part, each obtained from the
previous by merging two parts. -/
def TwinWidthLE (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ (N : ℕ) (P : Fin (N + 1) → Finpartition (univ : Finset V)),
    P 0 = ⊥ ∧ #(P (Fin.last N)).parts ≤ 1 ∧
    (∀ i : Fin N, IsMergeStep (P i.castSucc) (P i.succ)) ∧
    ∀ i, IsDPartition G (P i) d

/-! ### Decomposition trees and boolean-width (§4.2, p. 3:14) -/

/-- p. 3:14, footnote 5: a rooted binary tree whose leaves carry labels in `α`; every
internal node has exactly two children. -/
inductive DTree (α : Type*)
  | leaf : α → DTree α
  | node : DTree α → DTree α → DTree α

namespace DTree

variable {α : Type*}

/-- The labels of the leaves, left to right. -/
def leaves : DTree α → List α
  | leaf a => [a]
  | node l r => l.leaves ++ r.leaves

/-- Every rooted subtree, the tree itself included. -/
def subtrees : DTree α → List (DTree α)
  | leaf a => [leaf a]
  | node l r => node l r :: (l.subtrees ++ r.subtrees)

/-- Every rooted subtree except the whole tree: the subtrees hanging below an edge of `T`.
Each edge `e` of `T` is the edge above exactly one of them. -/
def properSubtrees : DTree α → List (DTree α)
  | leaf _ => []
  | node l r => l.subtrees ++ r.subtrees

end DTree

/-- p. 3:14: `T` is a decomposition tree of a graph on `V`: its leaves are in one-to-one
correspondence with `V` (no label repeats, every vertex is a label). -/
def IsDecompTree (T : DTree V) : Prop := T.leaves.Nodup ∧ ∀ v, v ∈ T.leaves

/-- p. 3:14: the number of different neighbourhoods in `B` of subsets `S ⊆ A`
(`S = ∅` included); boolean-width of the cut `(A, B)` is the base-2 logarithm of this count. -/
def nbhdCount (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  #(A.powerset.image (fun S => B.filter (fun b => ∃ a ∈ S, G.Adj a b)))

/-- p. 3:14: `G` has a decomposition tree `T` in which, for every edge `e` of `T`, the cut
`P_e = (A_e, B_e)` has at most `N` different neighbourhoods. Here `A_e` is the leaf set of the
subtree below `e` and `B_e` the rest of `V`. "boolw(G) ≤ k" is `BoolWidthLE G (2 ^ k)`. -/
def BoolWidthLE (G : SimpleGraph V) [DecidableRel G.Adj] (N : ℕ) : Prop :=
  ∃ T : DTree V, IsDecompTree T ∧
    ∀ S ∈ T.properSubtrees, nbhdCount G S.leaves.toFinset (univ \ S.leaves.toFinset) ≤ N

end TwinWidthI.BoolWidth
