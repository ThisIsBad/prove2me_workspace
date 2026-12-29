import Mathlib
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Hypergraph
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_BranchDecomposition
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Bias

namespace RobertsonSeymour1991.GM10.Minimax

/-- (3.2), p. 160: if there is a tree-labelling over `𝒜` then there is an exact tree-labelling over `𝒜`,
using the same tree. -/
theorem result_3_2 {E : Type} [Finite E] (κ : Set E → ℤ) (hκ : IsConnectivityFunction κ)
    (𝒜 : Set (Set E)) (h𝒜 : ∀ X ∈ 𝒜, κ X ≤ 0) (n : ℕ) (L : TreeLabelling κ 𝒜 n) :
    ∃ L' : TreeLabelling κ 𝒜 n, L'.T = L.T ∧ L'.IsExact := by sorry

end RobertsonSeymour1991.GM10.Minimax

