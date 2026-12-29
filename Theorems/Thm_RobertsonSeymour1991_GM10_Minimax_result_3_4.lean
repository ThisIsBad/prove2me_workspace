import Mathlib
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Hypergraph
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_BranchDecomposition
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Bias

namespace RobertsonSeymour1991.GM10.Minimax

/-- (3.4), p. 162: if there is no bias extending `𝒜` then there is an exact tree-labelling over `𝒜`. -/
theorem result_3_4 {E : Type} [Finite E] (κ : Set E → ℤ) (hκ : IsConnectivityFunction κ)
    (𝒜 : Set (Set E)) (h𝒜 : ∀ X ∈ 𝒜, κ X ≤ 0) :
    (¬ ∃ ℬ : Set (Set E), IsBias κ ℬ ∧ 𝒜 ⊆ ℬ) →
      ∃ (n : ℕ) (L : TreeLabelling κ 𝒜 n), L.IsExact := by sorry

end RobertsonSeymour1991.GM10.Minimax

