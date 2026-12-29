import Mathlib
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Hypergraph
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_BranchDecomposition
import Definitions.Def_RobertsonSeymour1991_GM10_Minimax_Bias

namespace RobertsonSeymour1991.GM10.Minimax

/-- (3.3), pp. 161–162: let `(T, α)` be an exact tree-labelling over `𝒜`, `(u, f)` an incidence of `T`
with `f = uw`, and `T₀` the component of `T\f` containing `u`. As `(v, e)` ranges over the incidences
of `T` with `v` a leaf of `T` in `V(T₀)` (here `e = vy`), the sets `E − α(v, e)` are mutually disjoint
and have union `E − α(u, f)`. -/
theorem result_3_3 {E : Type} [Finite E] (κ : Set E → ℤ) (hκ : IsConnectivityFunction κ)
    (𝒜 : Set (Set E)) (h𝒜 : ∀ X ∈ 𝒜, κ X ≤ 0) (n : ℕ) (L : TreeLabelling κ 𝒜 n) (hL : L.IsExact)
    (u w : Fin n) (huw : L.T.Adj u w) :
    (∀ v₁ y₁ v₂ y₂ : Fin n,
      (L.T.neighborSet v₁).ncard = 1 → L.T.Adj v₁ y₁ → (L.T.deleteEdges {s(u, w)}).Reachable u v₁ →
      (L.T.neighborSet v₂).ncard = 1 → L.T.Adj v₂ y₂ → (L.T.deleteEdges {s(u, w)}).Reachable u v₂ →
      v₁ ≠ v₂ → Disjoint (L.α v₁ y₁)ᶜ (L.α v₂ y₂)ᶜ) ∧
    {x : E | ∃ v y : Fin n, (L.T.neighborSet v).ncard = 1 ∧ L.T.Adj v y ∧
        (L.T.deleteEdges {s(u, w)}).Reachable u v ∧ x ∈ (L.α v y)ᶜ} = (L.α u w)ᶜ := by sorry

end RobertsonSeymour1991.GM10.Minimax

