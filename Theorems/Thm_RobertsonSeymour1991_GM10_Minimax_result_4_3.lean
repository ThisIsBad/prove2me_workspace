import Mathlib
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Hypergraph
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Tangle
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_BranchDecomposition

namespace RobertsonSeymour1991.GM10.Minimax

/-- (4.3), p. 165: for any hypergraph `G`, `max(β(G), γ(G)) = θ(G)` unless `γ(G) = 0` and `V(G) ≠ ∅`. -/
theorem result_4_3 {V E : Type} [Finite V] [Finite E] (G : Hypergraph V E)
    (h : ¬ (G.maxEdgeSize = 0 ∧ Nonempty V)) :
    max (branchWidth G) G.maxEdgeSize = G.tangleNumber := by sorry

end RobertsonSeymour1991.GM10.Minimax

