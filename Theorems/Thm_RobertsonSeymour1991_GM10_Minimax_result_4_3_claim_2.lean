import Mathlib
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Hypergraph
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Tangle
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_BranchDecomposition
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Bias
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Kappa0

namespace RobertsonSeymour1991.GM10.Minimax

/-- (4.3), proof, claim (2), p. 165. Context: `γ(G) > 0`, `k ≥ γ(G)`, `κ(X) = κ₀(X) − k` and
`𝒜 = {{e} : e ∈ E(G)}`. There is an exact tree-labelling over `𝒜` if and only if `β(G) ≤ k`. -/
theorem result_4_3_claim_2 {V E : Type} [Finite V] [Finite E] (G : Hypergraph V E)
    (hγ : 0 < G.maxEdgeSize) (k : ℕ) (hk : G.maxEdgeSize ≤ k) :
    (∃ (n : ℕ) (L : TreeLabelling (fun X : Set E => G.kappa0 X - (k : ℤ)) (Set.range (fun e : E => ({e} : Set E))) n), L.IsExact) ↔
      branchWidth G ≤ k := by sorry

end RobertsonSeymour1991.GM10.Minimax

