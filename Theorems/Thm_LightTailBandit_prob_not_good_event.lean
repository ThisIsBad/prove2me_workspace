import Mathlib
import Definitions.Def_FoundationsRL_Bandits_pullCount
import Definitions.Def_LightTailBandit_IsNoiseModel
import Definitions.Def_LightTailBandit_reward
import Definitions.Def_LightTailBandit_pseudoRegret
import Definitions.Def_LightTailBandit_rad
import Definitions.Def_LightTailBandit_IsUCBRun
import Definitions.Def_LightTailBandit_IsSERun
import Definitions.Def_LightTailBandit_goodEvent

open MeasureTheory ProbabilityTheory FoundationsRL.Bandits

namespace LightTailBandit

/-- **`P(Ḡ) ≤ 2KT^{1−η₂/2}`** (Simchi-Levi, Zheng, Zhu, *A Simple and Optimal Policy Design with Safety against Heavy-Tailed Risk
for Stochastic Bandits*, arXiv:2206.02969v6, Online Appendix, proof of
Theorem 5, p.17 (PDF p.54): "`G = {θ_k ∈ CI_{t,k}, ∀(t,k)}`. Then `P(Ḡ) ≤ … ≤ 2KT^{1−η/2}`").

For every admissible policy and tuning parameters `η₁, η₂ ≥ 0`, the probability that some arm `k`
and some `1 ≤ n ≤ T` with `n ≤ n_k` have `|Σ_{m ≤ n} ϵ_{t_k(m),k}| / n > rad(n)` is at most
`2 K T^{1 − η₂/2}`.

**Formalization Note.** Rounds are 0-based (Lean round `t < T` is the paper's round `t + 1`), arms are `Fin K`, the
noise is a table `ε t k` with a filtration `ℱ` (`IsNoiseModel`), and σ-subGaussian is read as the
moment-generating-function condition with variance proxy `σ²`. The exponent's `η` is undefined in
Theorem 5's proof; it is read as `η₂`, the parameter that bounds `n · rad(n)² ≥ σ² η₂ ln T`. -/
theorem prob_not_good_event {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) {K T : ℕ} (hK : 2 ≤ K) (hT : 3 ≤ T) (hKT : K ≤ T)
    {σ η₁ η₂ : ℝ} (hσ : 0 < σ) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂)
    (ε : ℕ → Fin K → Ω → ℝ) (a : ℕ → Ω → Fin K)
    (hε : IsNoiseModel μ ℱ T σ ε) (ha : IsAdaptedActions ℱ T a) :
    μ.real {ω | ¬ goodEvent σ η₁ η₂ T (ε · · ω) (a · ω)} ≤ 2 * K * (T : ℝ) ^ (1 - η₂ / 2) := by sorry

end LightTailBandit

