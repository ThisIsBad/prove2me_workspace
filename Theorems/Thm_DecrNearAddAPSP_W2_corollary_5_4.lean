import Mathlib
import Definitions.Def_DecrNearAddAPSP_W2_Graphs
import Definitions.Def_DecrNearAddAPSP_W2_Dynamic
import Definitions.Def_DecrNearAddAPSP_W2_Sampling

namespace DecrNearAddAPSP.W2

/-- **Corollary 5.4** (p. 27). There is a universal constant `C` such that: for every graph `G_0`
on `n` vertices with positive weights, every deletion sequence, every `q ∈ (0, 1)` and every
`α ∈ ℕ` bounding, for every outcome of `S` and every vertex `u`, the number of times `δ(u, S)`
changes, the expected total number of edge-vertex incidences ever in `E_S`,
`E_S[Σ_u #edges ever in E_S(u)]`, is at most `C·α·n/q + C`. -/
theorem corollary_5_4 : ∃ C : ℝ, ∀ (n : ℕ) (G₀ : WGraph (Fin n)) (σ : List (Upd n)) (q : ℝ)
    (α : ℕ), G₀.PosWeights → IsDelSeq G₀ σ → 0 < q → q < 1 →
    (∀ (S : Finset (Fin n)) (u : Fin n), distUpdates G₀ σ S u ≤ α) →
    sampleExp q (fun S => ∑ u : Fin n, (everInHier G₀ σ S u : ℝ)) ≤ C * α * n / q + C := by sorry

end DecrNearAddAPSP.W2

