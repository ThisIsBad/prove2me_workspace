import Mathlib
import Definitions.Def_LocalDOvS_SUS_sus
import Definitions.Def_LocalDOvS_SUS_susState
import Definitions.Def_LocalDOvS_SUS_histAt
import Definitions.Def_LocalDOvS_SUS_GoodEvent
import Definitions.Def_LocalDOvS_SUS_DiscConvex

open scoped NNReal

namespace LocalDOvS.SUS

/-- **The induction of the proof of Theorem 2 and (EC.16), pp.ec15 and ec17**
(Zhang–Zheng–Lavaei, arXiv:2012.02427v2), corrected. Let `f` be convex on `[N]` and let `ω` be
a tape in the good event `G` for `f`. Then along the run of the corrected shrinking uniform
sampling algorithm on `ω`, for every pick and tie rule, at every time `t` the two events of the
induction hold for the state `(S_k, x_{L,k}, x_{U,k})` of the iteration in progress:

1. `min_{x ∈ S_k} f(x) ≤ min_{x ∈ X} f(x) + ε/2`;
2. `min_{x ∈ {x_{L,k}, …, x_{U,k}}} f(x) = min_{x ∈ X} f(x)` (with `{x_{L,k}, …, x_{U,k}} ⊆ [N]`);

and if the algorithm stops at time `t` and returns `z`, then `z ∈ [N]` and
`f(z) ≤ min_{x ∈ X} f(x) + ε`.

**Formalization Note (correction).** The paper proves the two events "jointly with probability
at least `1 − (k − 1)δ/T_max`" by a per-iteration union bound over data-selected pairs; here
they hold surely on `G`, whose probability is bounded separately (`good_event`). Event 2 is
written "`[x_L, x_U] ⊆ [N]` and it contains a global minimizer", which is the printed equality.
Event 1 at the last iteration is (EC.16). -/
theorem eq_EC_16 (N : ℕ) (hN : 2 ≤ N) (σ : ℝ≥0) (hσ : 0 < σ) (ε : ℝ) (hε : 0 < ε)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (f : ℕ → ℝ) (hf : DiscConvex N f)
    (pick : SUSState → (ℕ → ℕ → ℝ) → ℕ × ℕ) (tie : SUSState → (ℕ → ℕ → ℝ) → Bool)
    (ω : ℕ × ℕ → ℝ) (hω : ω ∈ GoodEvent N σ ε δ f) (t : ℕ) :
    let A := sus N σ ε δ pick tie
    let st := susState N σ ε δ pick tie (histAt A ω t)
    ((∃ x ∈ actSet st, ∀ y ∈ Finset.Icc 1 N, f x ≤ f y + ε / 2) ∧
      (1 ≤ st.xL ∧ st.xU ≤ N ∧ ∃ x ∈ Finset.Icc st.xL st.xU, ∀ y ∈ Finset.Icc 1 N, f x ≤ f y)) ∧
    ∀ z, A (histAt A ω t) = Step.stop z →
      z ∈ Finset.Icc 1 N ∧ ∀ y ∈ Finset.Icc 1 N, f z ≤ f y + ε := by sorry

end LocalDOvS.SUS

