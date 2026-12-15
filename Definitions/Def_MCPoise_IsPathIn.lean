import Mathlib

namespace MCPoise

/-- The edges of a vertex list, consecutive vertices in order. The list `[a]` has none. -/
def pEdges {V : Type*} (p : List V) : List (Sym2 V) :=
  List.zipWith (fun a b => s(a, b)) p p.tail

/-- **A simple path of `G` from `a` to `b`, as a vertex list.**
Jain, Niaparast, Ravi, *Polylog Pairwise Poise: Approximating Multicommodity Multicast*, STOC 2027 submission (manuscript sha256 2c6a7cc5…), §2, p.9: "the set of all r_j-t paths in G"; p.21: "including the length-zero path when t = r_j".

**Formalization Note.** The one-vertex list `[a]` is the length-zero path from `a` to `a`, so a terminal
that coincides with its root has a path. The length of `p` is `(pEdges p).length`. -/
def IsPathIn {V : Type*} (G : SimpleGraph V) (a b : V) (p : List V) : Prop :=
  p.Nodup ∧ p.IsChain G.Adj ∧ p.head? = some a ∧ p.getLast? = some b

/-- The set of `a`–`b` simple paths of `G` with at most `d` edges: `P^j_t` of p.9 and p.15.
On a finite vertex type this set is finite (`Solutions/verification/MCPoise_sanity.lean`), so the `finsum`s
over it below are honest sums. -/
def pathSet {V : Type*} (G : SimpleGraph V) (a b : V) (d : ℕ) : Set (List V) :=
  {p | IsPathIn G a b p ∧ (pEdges p).length ≤ d}

/-- `∑_{p∈P : e∈p} f_p`, the load of the path flow `f` on the edge `e`, as in Junction-LP (p.10). -/
noncomputable def pathLoad {V : Type*} (P : Set (List V)) (f : List V → ℝ) (e : Sym2 V) : ℝ :=
  ∑ᶠ p ∈ {p ∈ P | e ∈ pEdges p}, f p

/-- `δ(v)`: the edges of `G` incident to `v`. -/
noncomputable def delta {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) :
    Finset (Sym2 V) :=
  open scoped Classical in Finset.univ.filter fun e => e ∈ G.edgeSet ∧ v ∈ e

end MCPoise
