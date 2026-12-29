import Mathlib
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Hypergraph
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Tangle
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_BranchDecomposition
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Bias
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Kappa0

namespace RobertsonSeymour1991.GM10.Minimax

/-- (4.3), proof, claim (1), p. 165. Context: `γ(G) > 0`, `k ≥ γ(G)`, `κ(X) = κ₀(X) − k` and
`𝒜 = {{e} : e ∈ E(G)}`. There is a bias extending `𝒜` if and only if `G` has a tangle of order `k + 1`. -/
theorem result_4_3_claim_1 {V E : Type} [Finite V] [Finite E] (G : Hypergraph V E)
    (hγ : 0 < G.maxEdgeSize) (k : ℕ) (hk : G.maxEdgeSize ≤ k) :
    (∃ ℬ : Set (Set E), IsBias (fun X : Set E => G.kappa0 X - (k : ℤ)) ℬ ∧ (Set.range (fun e : E => ({e} : Set E))) ⊆ ℬ) ↔
      ∃ 𝒯 : Set (G.Sub × G.Sub), G.IsTangle (k + 1) 𝒯 := by sorry

end RobertsonSeymour1991.GM10.Minimax

