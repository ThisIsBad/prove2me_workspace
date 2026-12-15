import Mathlib
import Definitions.Def_LocalDOvS_SUS_DiscConvex

namespace LocalDOvS.SUS

/-- **Lemma EC.7, p.ec12** (Zhang–Zheng–Lavaei, arXiv:2012.02427v2). Let `h` be convex on
`[1, M + a]` with integer `M ≥ 3` and `a ∈ [0, 1]`. Then the restriction `h̃` of `h` to `[M]` is
(discretely) convex. Furthermore, for `ε > 0`, if `max_{[M]} h̃ − min_{[M]} h̃ ≤ M/20 · ε`
(EC.7), then `min_{y ∈ [M']} h̃(2y − 1) − min_{x ∈ [1, M + a]} h(x) ≤ ε/2`, `M' := ⌈M/2⌉`.

**Formalization Note.** (EC.7) is written `h i − h j ≤ M/20 · ε` for all `i, j ∈ [M]`. The
conclusion is written "some odd grid point `2y − 1`, `y ∈ [M']`, satisfies
`h(2y − 1) ≤ h(x) + ε/2` for every `x ∈ [1, M + a]`", which is the printed inequality whenever
the minimum over `[1, M + a]` exists, and avoids a real infimum; no continuity is added.
`⌈M/2⌉ = (M + 1)/2` in natural-number division. -/
theorem lemma_EC_7 (h : ℝ → ℝ) (M : ℕ) (a : ℝ) (hM : 3 ≤ M) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hconv : ConvexOn ℝ (Set.Icc (1 : ℝ) (M + a)) h) :
    DiscConvex M (fun n => h n) ∧
    ∀ ε : ℝ, 0 < ε →
      (∀ i ∈ Finset.Icc 1 M, ∀ j ∈ Finset.Icc 1 M, h i - h j ≤ (M : ℝ) / 20 * ε) →
      ∃ y ∈ Finset.Icc 1 ((M + 1) / 2), ∀ x ∈ Set.Icc (1 : ℝ) (M + a),
        h ((2 * y - 1 : ℕ) : ℝ) ≤ h x + ε / 2 := by sorry

end LocalDOvS.SUS

