import Mathlib
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Hypergraph

namespace RobertsonSeymour1991.GM10.Minimax

variable {V E : Type}

/-- p. 165 (proof of (4.3)): for `X ⊆ E(G)`, `κ₀(X)` is the number of vertices of `G` incident both with
an edge in `X` and with an edge in `E(G) − X`. -/
noncomputable def Hypergraph.kappa0 (G : Hypergraph V E) (X : Set E) : ℤ :=
  ({v : V | (∃ e ∈ X, G.inc e v) ∧ ∃ e ∉ X, G.inc e v}.ncard : ℤ)

end RobertsonSeymour1991.GM10.Minimax
