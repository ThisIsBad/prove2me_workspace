import Mathlib
import Definitions.Def_ZeroSumFreeSubsetSums_Symmetrization
import Definitions.Def_ZeroSumFreeSubsetSums_TranslationBoundary

namespace ZeroSumFreeSubsetSums

/-- **Lemma 6.1** of Chao Liu, *A logarithmic error term for subset sums of zero-sum-free sets*, Hexagon,
hexagon:2610.00599v1, p. 8.
Let `C ⊆ G`, `H = ⟨C⟩` and `d > 0`. Suppose, for every `r ≥ 1`, either `rC* = H` or `|rC*| ≥ 2rd`. If
`b = min {|B|, |G \ B|} > d` and `|H| ≥ 2b`, then `max_{x ∈ C} λ_B(x) > d - d²/b`.

**Formalization Note.** `d` is any positive real, and `C` is neither assumed antisymmetric nor
zero-sum-free. A maximum over the finite set `C` exceeds a bound exactly when some `x ∈ C` does; the
hypotheses force `C` to be nonempty. -/
theorem lemma_6_1 {G : Type*} [AddCommGroup G] [Finite G] (C : Set G)
    (H : AddSubgroup G) (hH : H = AddSubgroup.closure C) (d : ℝ) (hd : 0 < d)
    (hexp : ∀ r : ℕ, 1 ≤ r → iterSumset r (symmetrization C) = (H : Set G) ∨
      2 * (r : ℝ) * d ≤ ((iterSumset r (symmetrization C)).ncard : ℝ))
    (B : Set G) (b : ℕ) (hb : b = min B.ncard (Bᶜ).ncard) (hdb : d < (b : ℝ))
    (hHb : 2 * b ≤ Nat.card H) :
    ∃ x ∈ C, d - d ^ 2 / (b : ℝ) < (translationBoundary B x : ℝ) := by sorry

end ZeroSumFreeSubsetSums

