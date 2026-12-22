import Mathlib
import Definitions.Def_SilverRateSC_pOf
import Definitions.Def_SilverRateSC_costV

namespace SilverRateSC

/-- **Lemma B.5.** Fix `1 ≤ c ≤ 2`, `a ≥ 8`, `p = p(c)`. For every `g ∈ [0, ∞)^r` and `Λ ≥ a`,
`[U_Λ(g)/c]^{1/p} ≤ Λ^{1/p} + ∑_{j=1}^r (a + g_j)^{1/p}`, where
`U_Λ(g) := sup_{B ∈ [0,∞)^r} V_Λ(g, B)`.

Liu, Ye, *Silver Rate Is (Almost) Optimal for Gradient Descent: The Strongly Convex Case*,
arXiv:2609.26873, Lemma B.5, p. 41 (definitions §B.1, pp. 37–38).

**Formalization Note** The supremum over `B` is unfolded: the bound is stated for every
`B ∈ [0, ∞)^r`, which is equivalent since `t ↦ (t/c)^{1/p}` is nondecreasing and continuous on
`[0, ∞)` (and forces the supremum to be finite). Vectors are `ℕ → ℝ` at positions `1, …, r`;
`V_Λ` is `costV`. -/
theorem lemma_B_5 (a c Λ : ℝ) (r : ℕ) (g : ℕ → ℝ) (hc1 : 1 ≤ c) (hc2 : c ≤ 2) (ha : 8 ≤ a)
    (hΛ : a ≤ Λ) (hg : ∀ j ∈ Finset.Icc 1 r, 0 ≤ g j) :
    ∀ B : ℕ → ℝ, (∀ j ∈ Finset.Icc 1 r, 0 ≤ B j) →
      (costV a c Λ r g B / c) ^ (1 / pOf c) ≤
        Λ ^ (1 / pOf c) + ∑ j ∈ Finset.Icc 1 r, (a + g j) ^ (1 / pOf c) := by sorry

end SilverRateSC

