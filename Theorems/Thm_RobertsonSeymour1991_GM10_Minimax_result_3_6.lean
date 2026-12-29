import Mathlib
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Hypergraph
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_BranchDecomposition
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Bias

namespace RobertsonSeymour1991.GM10.Minimax

/-- (3.6), p. 163: if there is an exact tree-labelling over `𝒜`, then either `E = ∅`, or `E ∈ 𝒜`, or there
is an exact tree-labelling `(T, α)` over `𝒜` with `α(v, e) ≠ E` for each leaf `v` and incident edge `e`. -/
theorem result_3_6 {E : Type} [Finite E] (κ : Set E → ℤ) (hκ : IsConnectivityFunction κ)
    (𝒜 : Set (Set E)) (h𝒜 : ∀ X ∈ 𝒜, κ X ≤ 0) :
    (∃ (n : ℕ) (L : TreeLabelling κ 𝒜 n), L.IsExact) →
      (Set.univ : Set E) = ∅ ∨ Set.univ ∈ 𝒜 ∨
        ∃ (n : ℕ) (L : TreeLabelling κ 𝒜 n), L.IsExact ∧
          ∀ v w : Fin n, L.T.Adj v w → (L.T.neighborSet v).ncard = 1 → L.α v w ≠ Set.univ := by sorry

end RobertsonSeymour1991.GM10.Minimax

