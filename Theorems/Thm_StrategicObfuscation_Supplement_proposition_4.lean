import Mathlib
import Definitions.Def_StrategicObfuscation_IsDetection
import Definitions.Def_StrategicObfuscation_IsEffort
import Definitions.Def_StrategicObfuscation_Supplement_IsInvestmentEnvironment
import Definitions.Def_StrategicObfuscation_Supplement_IsInvestmentEquilibrium

open Set

namespace StrategicObfuscation.Supplement

/-- **Proposition 4: the investment equilibrium exists and is unique.**
Figueroa & Lemus, *The Benefit of the Doubt: Decision Making under Strategic Obfuscation*,
SSRN 3840423 (version of April 4, 2022), Proposition 4, p.16 (PDF p.16); proof p.29 (PDF p.29).

Let `0 < c < V`, `g > 0`, `π` a detection probability, `E` an effort selection, `0 ≤ µ0 < µS ≤ 1`,
`F` the cost distribution on `[0, A]` and `σ ∈ [0, 1]`.
1. If `α ↦ e(α, σ)` is continuous on `[0, 1]` and `e ↦ π(σ, e)` on `[0, ∞)`, an investment
   equilibrium `(p∗, k∗)` (Definition 2) exists.
2. Any two investment equilibria have the same `p∗`.
3. Any two have the same `k∗`, provided either `σ < 1` and `π(σ, ·)` is differentiable on `(0, ∞)`,
   or `σ = 1` and `p∗ < 1` (then every equilibrium of the game at `p∗` has `U_V − U_0 = g`).

**Formalization Note** The proof's "`H(·)` is continuous" is read as continuity of `e(·, σ)` and
`π(σ, ·)`, as in the published `obfuscation_equilibria`: without it the game itself can have no
equilibrium at some priors. Uniqueness of `p∗` needs only Proposition 3 and `F` nondecreasing.
Uniqueness of `k∗` needs the difference `U_V − U_0` to be single-valued at `p∗`: it fails for a
kinked `π(σ, ·)` with `F` flat around two values of `k`, and at `σ = 1`, `µS = 1`, where `(0, 0, 0)`
and `(e(1,1), 1, 1)` are both equilibria of the game at `p∗ = 1` (off-path beliefs) and `F(k) = 1` for
both values of `k` once `A` is small. Only `σ = 1` with `p∗ = 1` is excluded at `σ = 1`.
Differentiability is Assumption 1's. -/
theorem proposition_4 {V c g μ0 μS A : ℝ} {π : ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hc : 0 < c) (hcV : c < V) (hg : 0 < g)
    (hπ : IsDetection π) (hE : IsEffort π g E)
    (hF : IsInvestmentEnvironment F A μ0 μS)
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    (ContinuousOn (fun α => E α σ) (Icc 0 1) → ContinuousOn (π σ) (Ici 0) →
      ∃ p k : ℝ, IsInvestmentEquilibrium π V c g E F μ0 μS σ p k) ∧
    (∀ p k p' k' : ℝ, IsInvestmentEquilibrium π V c g E F μ0 μS σ p k →
      IsInvestmentEquilibrium π V c g E F μ0 μS σ p' k' → p = p') ∧
    ((σ < 1 → DifferentiableOn ℝ (π σ) (Ioi 0)) →
      ∀ p k p' k' : ℝ, IsInvestmentEquilibrium π V c g E F μ0 μS σ p k →
      IsInvestmentEquilibrium π V c g E F μ0 μS σ p' k' → (σ < 1 ∨ p < 1) → k = k') := by sorry

end StrategicObfuscation.Supplement

