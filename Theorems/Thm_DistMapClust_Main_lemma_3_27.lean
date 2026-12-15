import Mathlib
import Definitions.Def_DistMapClust_Main_Norms

namespace DistMapClust.Main

/-- Lemma 3.27 (p. 42). Columns of `M₂` outside `A` are each dominated by at least `1/ε` columns of
`M₁` in `A`, through pairwise disjoint sets `N(i')`; columns in `A` are dominated by the same column
of `M₁`. Then `f(M₂) ≤ (1 + ε) f(M₁)` for every monotone column-symmetric norm `f`. `B` is the
complement of `A`; `ε > 0` is arbitrary (§3 fixes `ε ∈ (0, 1/48)`). -/
theorem lemma_3_27 {d n : ℕ} (ε : ℝ) (hε : 0 < ε)
    (f : Mat d n → ℝ) (hf : IsMonotoneMatrixNorm f) (hcs : IsColumnSymmetric f)
    (M₁ M₂ : Mat d n) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (A : Finset (Fin n)) (N : Fin n → Finset (Fin n))
    (h1 : ∀ i ∈ A, ∀ r, M₂ r i ≤ M₁ r i)
    (h2 : ∀ i' ∉ A, N i' ⊆ A ∧ 1 / ε ≤ ((N i').card : ℝ) ∧ ∀ i ∈ N i', ∀ r, M₂ r i' ≤ M₁ r i)
    (h3 : ∀ i ∈ A, ∀ i' ∉ A, ∀ i'' ∉ A, i ∈ N i' → i ∈ N i'' → i' = i'') :
    f M₂ ≤ (1 + ε) * f M₁ := by sorry

end DistMapClust.Main

