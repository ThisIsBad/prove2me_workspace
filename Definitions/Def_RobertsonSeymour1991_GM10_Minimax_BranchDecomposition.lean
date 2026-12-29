import Mathlib
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Hypergraph

namespace RobertsonSeymour1991.GM10.Minimax

variable {V E : Type}

/-- p. 159: a ternary tree: a tree in which every vertex has valency 1 or 3. -/
def IsTernaryTree {W : Type} (T : SimpleGraph W) : Prop :=
  T.IsTree ∧ ∀ w, (T.neighborSet w).ncard = 1 ∨ (T.neighborSet w).ncard = 3

/-- p. 164: a branch-decomposition `(T, τ)` of `G`; the tree is on `Fin n`, and `τ` is stored as the
inverse bijection `E(G) → leaves of T`. -/
structure BranchDecomposition (G : Hypergraph V E) (n : ℕ) where
  T : SimpleGraph (Fin n)
  ternary : IsTernaryTree T
  τ : E → Fin n
  τ_injective : Function.Injective τ
  τ_leaf : ∀ f, (T.neighborSet (τ f)).ncard = 1
  τ_onto_leaves : ∀ t, (T.neighborSet t).ncard = 1 → ∃ f, τ f = t

namespace BranchDecomposition

variable {G : Hypergraph V E} {n : ℕ}

/-- p. 164: the order of the edge `uw` of `T`. -/
noncomputable def edgeOrder (D : BranchDecomposition G n) (u w : Fin n) : ℕ :=
  {v : V | ∃ f₁ f₂ : E, G.inc f₁ v ∧ G.inc f₂ v ∧
    (D.T.deleteEdges {s(u, w)}).Reachable u (D.τ f₁) ∧
    (D.T.deleteEdges {s(u, w)}).Reachable w (D.τ f₂)}.ncard

/-- p. 164: the width, the maximum order of an edge of `T`. -/
noncomputable def width (D : BranchDecomposition G n) : ℕ :=
  sSup {k | ∃ u w, D.T.Adj u w ∧ D.edgeOrder u w = k}

end BranchDecomposition

/-- p. 164: the branch-width `β(G)` (`0` if `|E(G)| ≤ 1`). -/
noncomputable def branchWidth (G : Hypergraph V E) : ℕ :=
  if Nat.card E ≤ 1 then 0 else sInf {k | ∃ (n : ℕ) (D : BranchDecomposition G n), D.width = k}

end RobertsonSeymour1991.GM10.Minimax
