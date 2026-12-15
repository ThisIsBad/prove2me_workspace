import Mathlib
import Definitions.Def_DecrNearAddAPSP_W2_Graphs

namespace DecrNearAddAPSP.W2

/-- **Lemma 6.4** (p. 43). Let `G` have positive weights, let `S_{i+1} ⊆ S_i ⊆ V` be two consecutive
levels of the hierarchy, `E_{i+1} = E_{S_{i+1}}`, and for `u ∈ S_i` let
`G_{i+1}(u) = (V, E_{i+1} ∪ E(u))`. For any `u ∈ S_i` and `v ∈ C_G(u)`: (1)
`δ_G(u, v) = δ_{G_{i+1}(u)}(u, v)`; (2) `C_{G_{i+1}(u)}(u) = C_G(u)`, where
`C_H(u) = {x : δ_H(x, u) < δ_H(x, S_{i+1})}`. -/
theorem lemma_6_4 {n : ℕ} (G : WGraph (Fin n)) (Si Si1 : Finset (Fin n)) (hpos : G.PosWeights)
    (hsub : Si1 ⊆ Si) (u v : Fin n) (hu : u ∈ Si) (hv : v ∈ G.cluster Si1 u) :
    G.dist u v = (G.restrict (G.hierEdges Si1 ∪ G.incident u)).dist u v ∧
    (G.restrict (G.hierEdges Si1 ∪ G.incident u)).cluster Si1 u = G.cluster Si1 u := by sorry

end DecrNearAddAPSP.W2

