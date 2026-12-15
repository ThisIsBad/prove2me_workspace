import Mathlib
import Definitions.Def_DecrNearAddAPSP_W2_Graphs
import Definitions.Def_DecrNearAddAPSP_W2_Dynamic
import Definitions.Def_DecrNearAddAPSP_W2_Sampling

namespace DecrNearAddAPSP.W2

/-- **Lemma 5.3** (p. 26). There is a universal constant `C` such that: for every graph `G_0` with
positive weights, every deletion sequence, every `q ∈ (0, 1)`, every vertex `u` and every `α ∈ ℕ`
bounding, for every outcome of `S`, the number of distance updates between `u` and `S`, the expected
number of edges ever in `E_S(u)` (over `S` formed by selecting each vertex independently with
probability `q`) is at most `C·α/q + C`. -/
theorem lemma_5_3 : ∃ C : ℝ, ∀ (n : ℕ) (G₀ : WGraph (Fin n)) (σ : List (Upd n)) (q : ℝ)
    (u : Fin n) (α : ℕ), G₀.PosWeights → IsDelSeq G₀ σ → 0 < q → q < 1 →
    (∀ S : Finset (Fin n), distUpdates G₀ σ S u ≤ α) →
    sampleExp q (fun S => (everInHier G₀ σ S u : ℝ)) ≤ C * α / q + C := by sorry

end DecrNearAddAPSP.W2

