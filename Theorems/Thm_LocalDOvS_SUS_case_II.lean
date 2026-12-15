import Mathlib
import Definitions.Def_LocalDOvS_SUS_DiscConvex

namespace LocalDOvS.SUS

/-- **Case II of the proof of Theorem 2, pp.ec16–ec17** (Zhang–Zheng–Lavaei,
arXiv:2012.02427v2), with the corrected interval of Lemma EC.8. Let `f` be convex on `[N]`,
`S = {x₀ + j·s : j < M} ⊆ [N]` with `M ≥ 3`, `s ≥ 1`, and bounds `x_L, x_U` with
`min S − s ≤ x_L ≤ min S`, `max S ≤ x_U ≤ max S + s`, `[x_L, x_U] ⊆ [N]`, such that some
global minimizer of `f` on `[N]` lies in `{x_L, …, x_U}` and `max_S f − min_S f ≤ M/20 · ε`.
Then after the Type-II Operation the new active set
`S' = {x₀ + j·2s : j < ⌈M/2⌉}` satisfies `min_{S'} f ≤ min_X f + ε/2`.

**Formalization Note.** The conclusion is "some point of `S'` is `ε/2`-optimal on `[N]`". The
hypotheses are exactly the two facts the proof has at this point: the corrected interval of
Lemma EC.8 and (EC.13). Because the corrected interval may extend up to `s` to the left of
`min S`, this includes a case the printed proof (which applies Lemma EC.7 with right padding
only) does not treat. `⌈M/2⌉ = (M + 1)/2`. -/
theorem case_II (N : ℕ) (f : ℕ → ℝ) (hf : DiscConvex N f) (ε : ℝ) (hε : 0 < ε)
    (x₀ s M xL xU : ℕ) (hM : 3 ≤ M) (hs : 1 ≤ s)
    (hS : ∀ j < M, x₀ + j * s ∈ Finset.Icc 1 N)
    (hL : (x₀ : ℤ) - s ≤ xL) (hL' : xL ≤ x₀)
    (hU : x₀ + (M - 1) * s ≤ xU) (hU' : xU ≤ x₀ + (M - 1) * s + s)
    (hLU : 1 ≤ xL ∧ xU ≤ N)
    (hmin : ∃ z ∈ Finset.Icc xL xU, ∀ y ∈ Finset.Icc 1 N, f z ≤ f y)
    (hspread : ∀ i < M, ∀ j < M, f (x₀ + i * s) - f (x₀ + j * s) ≤ (M : ℝ) / 20 * ε) :
    ∃ j < (M + 1) / 2, ∀ y ∈ Finset.Icc 1 N, f (x₀ + j * (2 * s)) ≤ f y + ε / 2 := by sorry

end LocalDOvS.SUS

