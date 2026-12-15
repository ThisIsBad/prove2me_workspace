import Mathlib
import Definitions.Def_PinningSync_Strong_Setting

namespace PinningSync.Tree

open Matrix Kronecker Filter Topology

/-! ### Section 4: networks with a directed spanning tree in Frobenius normal form

`blk : Fin N → Fin M` assigns each (follower) vertex its strongly connected component;
component `j : Fin M` is the paper's component `j + 2`, and the order of `Fin M` is the order
of the Frobenius normal form (4.2)/(4.3). The leader (the reference state `s`) is the paper's
component 1. -/

/-- The zero upper blocks of (4.2)/(4.3): a connection `j → i` between distinct vertices only
comes from an earlier or the same component. -/
def IsBlockLowerTriangular {N M : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (blk : Fin N → Fin M) :
    Prop :=
  ∀ i j, i ≠ j → 0 < G i j → blk j ≤ blk i

/-- An edge `a → b` inside one component. -/
def blockEdge {N M : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (blk : Fin N → Fin M) (a b : Fin N) :
    Prop :=
  a ≠ b ∧ blk a = blk b ∧ 0 < G b a

/-- Every component is strongly connected inside itself (each diagonal block `G̃ⱼ`
irreducible, Lemma 4.1). -/
def BlocksStronglyConnected {N M : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (blk : Fin N → Fin M) :
    Prop :=
  ∀ i j, blk i = blk j → i ≠ j → Relation.TransGen (blockEdge G blk) i j

/-- The augmented network `G̃` (leader plus followers) has a directed spanning tree rooted at
the leader: every vertex is reached from some pinned vertex `k` (`d k > 0`, an edge from the
leader to `k`) along edges of `G`. -/
def HasLeaderSpanningTree {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (d : Fin N → ℝ) : Prop :=
  ∀ i, ∃ k, 0 < d k ∧ Relation.ReflTransGen (PinningSync.Strong.edge G) k i

/-- The vertices of component `j`. -/
abbrev Blk {N M : ℕ} (blk : Fin N → Fin M) (j : Fin M) : Type :=
  {i : Fin N // blk i = j}

/-- `G̃ⱼ`: the diagonal block of `G - D̃` on component `j`. -/
def Gtil {N M : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (d : Fin N → ℝ) (blk : Fin N → Fin M)
    (j : Fin M) : Matrix (Blk blk j) (Blk blk j) ℝ :=
  (G - diagonal d).submatrix Subtype.val Subtype.val

/-- `Aⱼ`: the within-component part of `G` on component `j`, with zero row sums (off-diagonal
entries of `G`, diagonal equal to minus the within-component off-diagonal row sum). -/
def Ablk {N M : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (blk : Fin N → Fin M) (j : Fin M) :
    Matrix (Blk blk j) (Blk blk j) ℝ :=
  fun a b => if a = b then -∑ k : Blk blk j, (if k = a then 0 else G a.val k.val)
    else G a.val b.val

/-- `Π̃ⱼ = diag(Πⱼ)`: the restriction of the weight vector `π` to component `j`, as a diagonal
matrix. -/
def Pitil {N M : ℕ} (π : Fin N → ℝ) (blk : Fin N → Fin M) (j : Fin M) :
    Matrix (Blk blk j) (Blk blk j) ℝ :=
  diagonal (fun a => π a.val)

/-- Condition (4.8) on component `j`: `2θ Π̃ⱼ + c (Π̃ⱼ G̃ⱼ + G̃ⱼᵀ Π̃ⱼ) < 0`. -/
def cond48 {N M : ℕ} (θ c : ℝ) (G : Matrix (Fin N) (Fin N) ℝ) (d : Fin N → ℝ) (π : Fin N → ℝ)
    (blk : Fin N → Fin M) (j : Fin M) : Prop :=
  (-((2 * θ) • Pitil π blk j
      + c • (Pitil π blk j * Gtil G d blk j + (Gtil G d blk j)ᵀ * Pitil π blk j))).PosDef

/-- Definition 4.6: the outer in-degree `C_{jk}` of a vertex, the total weight from the earlier
(follower) components to it. -/
def outerIn {N M : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (blk : Fin N → Fin M) (i : Fin N) : ℝ :=
  ∑ k, if blk k < blk i then G i k else 0

/-- `Cⱼ = diag(C_{j1}, …, C_{jpⱼ})`. -/
def Cdiag {N M : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (blk : Fin N → Fin M) (j : Fin M) :
    Matrix (Blk blk j) (Blk blk j) ℝ :=
  diagonal (fun a => outerIn G blk a.val)

/-- `D̄ⱼ`: the pinning gains of component `j`, as a diagonal matrix. -/
def Dbar {N M : ℕ} (d : Fin N → ℝ) (blk : Fin N → Fin M) (j : Fin M) :
    Matrix (Blk blk j) (Blk blk j) ℝ :=
  diagonal (fun a => d a.val)

/-- `Āⱼ = ½ (Π̃ⱼ Aⱼ + Aⱼᵀ Π̃ⱼ)`. -/
noncomputable def Abar {N M : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (π : Fin N → ℝ) (blk : Fin N → Fin M)
    (j : Fin M) : Matrix (Blk blk j) (Blk blk j) ℝ :=
  (1 / 2 : ℝ) • (Pitil π blk j * Ablk G blk j + (Ablk G blk j)ᵀ * Pitil π blk j)

end PinningSync.Tree
