import Mathlib
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Hypergraph
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Tangle
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_BranchDecomposition

namespace RobertsonSeymour1991.GM10.Minimax

/-- (4.3), proof, claim (3), p. 166. Context: `γ(G) > 0`. For all `k ≥ γ(G)`, `G` has a tangle of order
`k + 1` if and only if `k < β(G)`. -/
theorem result_4_3_claim_3 {V E : Type} [Finite V] [Finite E] (G : Hypergraph V E)
    (hγ : 0 < G.maxEdgeSize) :
    ∀ k : ℕ, G.maxEdgeSize ≤ k →
      ((∃ 𝒯 : Set (G.Sub × G.Sub), G.IsTangle (k + 1) 𝒯) ↔ k < branchWidth G) := by sorry

end RobertsonSeymour1991.GM10.Minimax

