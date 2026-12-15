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

/-- **Concentration of an arm's first `n` noises** (Simchi-Levi, Zheng, Zhu, *A Simple and Optimal Policy Design with Safety against Heavy-Tailed Risk
for Stochastic Bandits*, arXiv:2206.02969v6, Online Appendix,
proof of Lemma 2, p.1 (PDF p.38): "`P(Σ_{n'=1}^n ϵ_{t_2(n'),2} / n > δ) ≤ 2exp(−nδ²/(2σ²))`"; used as
"concentration of subGaussian variables" in (19)–(26)).

For every admissible policy, every arm `k`, every `n ≥ 1` and every `y ≥ 0`, the noise
`Σ_{m ≤ n} ϵ_{t_k(m),k}` of the first `n` pulls of arm `k` within the horizon (`armSum`) satisfies
`P(armSum ≥ n y) ≤ exp(−n y²/(2σ²))` and `P(armSum ≤ −n y) ≤ exp(−n y²/(2σ²))`.

**Formalization Note.** Rounds are 0-based (Lean round `t < T` is the paper's round `t + 1`), arms are `Fin K`, the
noise is a table `ε t k` with a filtration `ℱ` (`IsNoiseModel`), and σ-subGaussian is read as the
moment-generating-function condition with variance proxy `σ²`. The bound is stated one-sided in each
direction and for the adaptively sampled pulls; a union of the two sides gives the printed
two-sided line. -/
theorem pull_count_concentration {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) {K T : ℕ} (hK : 2 ≤ K) (hT : 3 ≤ T) (hKT : K ≤ T)
    {σ : ℝ} (hσ : 0 < σ)
    (ε : ℕ → Fin K → Ω → ℝ) (a : ℕ → Ω → Fin K)
    (hε : IsNoiseModel μ ℱ T σ ε) (ha : IsAdaptedActions ℱ T a)
    (k : Fin K) (n : ℕ) (hn : 1 ≤ n) (y : ℝ) (hy : 0 ≤ y) :
    μ.real {ω | n * y ≤ armSum T (ε · · ω) (a · ω) k n} ≤ Real.exp (-(n * y ^ 2) / (2 * σ ^ 2)) ∧
      μ.real {ω | armSum T (ε · · ω) (a · ω) k n ≤ -(n * y)} ≤
        Real.exp (-(n * y ^ 2) / (2 * σ ^ 2)) := by sorry

end LightTailBandit

