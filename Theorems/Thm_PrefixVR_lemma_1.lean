import Mathlib
import Definitions.Def_PrefixVR_Variation
import Definitions.Def_PrefixVR_step
import Definitions.Def_PrefixVR_Sample
import Definitions.Def_PrefixVR_run

namespace PrefixVR

/-- **Lemma 1 (the finite-window error bound).** Jiang, Wang, Yang, Li, Zhang (manuscript, sha256
ed33106a…), Lemma 1, Eqs. (8)–(9), p.6: suppose (2) holds; initialize `v₁ = ∇f(x₁)` and update
the estimators by (5)–(7) with the sampling rules of Algorithm 1; with `e_t := v_t − ∇f(x_t)`,
`S_t := 𝔼‖x_{t+1} − x_t‖²` (`t ≥ 1`), `S_t := 0` (`t ≤ 0`):
`𝔼‖e_t‖² ≤ δ² ∑_{j=1}^{2n} S_{t−j}` (8) and `∑_{t=1}^T 𝔼‖e_t‖² ≤ 2nδ² ∑_{t=1}^T S_t` (9), for any
integer `T ≥ 1`.

Stated for Algorithm 1 run with horizon `T` (any stepsize `η`, any `x₁`): (8) for every time
`1 ≤ t ≤ T + 1` (every time whose `v_t` the run computes), and (9) for every `T' ≤ T`.

**Formalization Note.** `g i` stands for `∇fᵢ`, (2) is `Variation g δ` and `∇f` is the average
`gradAvg g`, so `v₁ = gradAvg g x₁` is the paper's initialization; no smoothness is assumed. The
window term `S_{t−j}` with `t − j ≤ 0` is `0`, written as the guard `j < t`. Expectations are over
`Sample n T`; `S_u` is `moveEnergy`. -/
theorem lemma_1 {n d : ℕ} [NeZero n]
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δ : ℝ)
    (hvar : Variation g δ) (η : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    (∀ t : ℕ, 1 ≤ t → t ≤ T + 1 →
      expect (fun ω : Sample n T => ‖vIter g η x₁ ω t - gradAvg g (xIter g η x₁ ω t)‖ ^ 2)
        ≤ δ ^ 2 * ∑ j ∈ Finset.Icc 1 (2 * n),
            (if j < t then moveEnergy g η x₁ T (t - j) else 0)) ∧
    (∀ T' : ℕ, T' ≤ T →
      ∑ t ∈ Finset.Icc 1 T',
          expect (fun ω : Sample n T => ‖vIter g η x₁ ω t - gradAvg g (xIter g η x₁ ω t)‖ ^ 2)
        ≤ 2 * n * δ ^ 2 * ∑ t ∈ Finset.Icc 1 T', moveEnergy g η x₁ T t) := by sorry

end PrefixVR

