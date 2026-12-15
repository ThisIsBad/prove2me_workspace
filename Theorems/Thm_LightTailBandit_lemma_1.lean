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

/-- **Lemma 1** (Simchi-Levi, Zheng, Zhu, *A Simple and Optimal Policy Design with Safety against Heavy-Tailed Risk
for Stochastic Bandits*, arXiv:2206.02969v6, Lemma 1, p.9), with the
noise condition read as the sub-Gaussian MGF bound (corrected hypothesis).

For every admissible policy, the genuine noise `N(T) = Σ_t ϵ_{t,a_t}` is integrable with mean `0`, and for every
`x ≥ 0`, `P(N(T) ≥ x) ≤ exp(−x²/(2σ²T))` and `P(N(T) ≤ −x) ≤ exp(−x²/(2σ²T))`.

**Formalization Note.** Rounds are 0-based (Lean round `t < T` is the paper's round `t + 1`), arms are `Fin K`, the
noise is a table `ε t k` with a filtration `ℱ` (`IsNoiseModel`), and σ-subGaussian is read as the
moment-generating-function condition with variance proxy `σ²`. Under the tail display of p.8 alone the
lemma is false (two-point noise, `T = 36`), hence the MGF hypothesis. `x` is nonnegative. -/
theorem lemma_1 {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) {K T : ℕ} (hK : 2 ≤ K) (hT : 3 ≤ T) (hKT : K ≤ T)
    {σ : ℝ} (hσ : 0 < σ)
    (ε : ℕ → Fin K → Ω → ℝ) (a : ℕ → Ω → Fin K)
    (hε : IsNoiseModel μ ℱ T σ ε) (ha : IsAdaptedActions ℱ T a) :
    Integrable (fun ω => genuineNoise T (ε · · ω) (a · ω)) μ ∧
    (∫ ω, genuineNoise T (ε · · ω) (a · ω) ∂μ = 0) ∧
      ∀ x : ℝ, 0 ≤ x →
        μ.real {ω | x ≤ genuineNoise T (ε · · ω) (a · ω)} ≤ Real.exp (-x ^ 2 / (2 * σ ^ 2 * T)) ∧
        μ.real {ω | genuineNoise T (ε · · ω) (a · ω) ≤ -x} ≤ Real.exp (-x ^ 2 / (2 * σ ^ 2 * T)) := by sorry

end LightTailBandit

