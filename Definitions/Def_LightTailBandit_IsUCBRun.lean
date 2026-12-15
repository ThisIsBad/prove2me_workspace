import Mathlib
import Definitions.Def_FoundationsRL_Bandits_pullCount
import Definitions.Def_LightTailBandit_reward
import Definitions.Def_LightTailBandit_rad

open FoundationsRL.Bandits

namespace LightTailBandit

/-- **A run of UCB with the bonus (6)** (arXiv:2206.02969v6, Algorithm 2, p.11, with `rad` of
(6), p.19): "Pull the arm with the highest UCB (randomly select one if a tie happens):
`argmax_k θ̂_{t−1,k} + rad(n_{t−1,k})`."

Along one sample path (mean vector `θ`, noise row `e`, actions `h`), the actions are a run of UCB
with horizon `T` when, for every round `t < T`:
1. if some arm has not been pulled before round `t`, then `h t` is an arm not pulled before `t`;
2. if every arm has been pulled before round `t`, then `h t` maximizes the index
   `empMean θ e h t k + rad σ η₁ η₂ T K (pullCount h t k)` over all arms `k`.

**Formalization Note.** Rounds are 0-based; `pullCount h t k` counts pulls in rounds `s < t`
(the paper's `n_{t−1,k}` at its round `t`). Clause 1 is the convention `rad(0) = +∞` for an arm
with no sample, which the page leaves undefined. Ties (in either clause) may be broken in any
way, deterministic or randomized, so the predicate describes every run of the algorithm. -/
def IsUCBRun {K : ℕ} (σ η₁ η₂ : ℝ) (T : ℕ) (θ : Fin K → ℝ) (e : ℕ → Fin K → ℝ)
    (h : ℕ → Fin K) : Prop :=
  ∀ t < T,
    ((∃ k, pullCount h t k = 0) → pullCount h t (h t) = 0) ∧
    ((∀ k, pullCount h t k ≠ 0) → ∀ k,
      empMean θ e h t k + rad σ η₁ η₂ T K (pullCount h t k) ≤
        empMean θ e h t (h t) + rad σ η₁ η₂ T K (pullCount h t (h t)))

end LightTailBandit
