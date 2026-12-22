import Mathlib
import Definitions.Def_ConvexOptAlg_SmoothGD_Defs
import Definitions.Def_KatyushaNs_favg
import Definitions.Def_PrefixVR_step
import Definitions.Def_PrefixVR_Sample
import Definitions.Def_PrefixVR_run

namespace PrefixVR

/-- **Theorem 1.** Jiang, Wang, Yang, Li, Zhang, *Memory-efficient Finite-sum Optimization without
Full Gradient Refreshes* (manuscript, sha256 ed33106a…), Theorem 1, Eq. (10), p.6: "Under
Assumptions 1 and 2, run Algorithm 1 with η = 1/(2L√2n). Then, for every T ≥ 1,
𝔼‖∇f(x_τ)‖² ≤ 4L√2nΔ_f/T. The method makes at most n + 5T component-gradient queries and uses
O(d) working memory."

For every `n ≥ 1`, `d`, `L > 0`, components `fᵢ` satisfying Assumption 1 with gradient maps
`g i = ∇fᵢ`, `f = (1/n) ∑ fᵢ` bounded below, every `x₁` and `T ≥ 1`, Algorithm 1 with
`η = 1/(2L√(2n))`:
1. `𝔼‖∇f(x_τ)‖² ≤ 4L√(2n)(f(x₁) − f_*)/T`, the expectation over `τ` and all estimator samples;
2. on every outcome, the query log has length at most `n + 5T`.

**Formalization Note.** Assumption 1 is `0 < L` and `IsBetaSmooth (fi i) (g i) L` for every `i`
(published `ConvexOptAlg.SmoothGD.IsBetaSmooth`); Assumption 2 is `BddBelow (Set.range f)` with
`f_* = ⨅ x, f x`; `f = KatyushaNs.favg fi`; `∇f` is Mathlib's `gradient`. The run (`run`, built
from `init` and `step`) reaches the gradients only through the logging oracle, so the length of
`queryLog` is the number of component-gradient queries. The O(d) working-memory clause is read
structurally: the algorithm is the iteration of `step` on `State d`, a record of four vectors of
`ℝᵈ` (current point, active estimate, prefix accumulator, saved output); no stored object grows
with `n` or `T`. -/
theorem theorem_1 {n d : ℕ} [NeZero n] (fi : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (L : ℝ) (hL : 0 < L)
    (hA1 : ∀ i, ConvexOptAlg.SmoothGD.IsBetaSmooth (fi i) (g i) L)
    (hA2 : BddBelow (Set.range (KatyushaNs.favg fi)))
    (x₁ : EuclideanSpace ℝ (Fin d)) (T : ℕ) (hT : 1 ≤ T) :
    expect (fun ω : Sample n T =>
        ‖gradient (KatyushaNs.favg fi)
          (output g (1 / (2 * L * Real.sqrt (2 * n))) x₁ ω)‖ ^ 2)
      ≤ 4 * L * Real.sqrt (2 * n) * (KatyushaNs.favg fi x₁ - ⨅ x, KatyushaNs.favg fi x) / T ∧
    ∀ ω : Sample n T,
      (queryLog g (1 / (2 * L * Real.sqrt (2 * n))) x₁ ω).length ≤ n + 5 * T := by sorry

end PrefixVR

