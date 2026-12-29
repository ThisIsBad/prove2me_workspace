import Mathlib
import Definitions.Def_StrategicObfuscation_IsDetection
import Definitions.Def_StrategicObfuscation_IsEffort
import Definitions.Def_StrategicObfuscation_Supplement_IsInvestmentEnvironment
import Definitions.Def_StrategicObfuscation_Supplement_IsInvestmentEquilibrium

open Set

namespace StrategicObfuscation.Supplement

/-- **Proposition 5: `p∗` and `k∗` are weakly increasing in `σ` and `g`.**
Figueroa & Lemus, *The Benefit of the Doubt: Decision Making under Strategic Obfuscation*,
SSRN 3840423 (version of April 4, 2022), Proposition 5, p.16 (PDF p.16); proof pp.30–31 (PDF pp.30–31).

Let `0 < c < V`, `0 ≤ µ0 < µS ≤ 1` and `F` the cost distribution on `[0, A]`.
1. (in `σ`) For `g > 0`, a detection probability `π`, an effort selection `E` for `g`, and
   `0 ≤ σ < σ′ ≤ 1`: every investment equilibrium `(p, k)` at `σ` and every `(p′, k′)` at `σ′` satisfy
   `p ≤ p′` and `k ≤ k′`.
2. (in `g`) For `0 < g < g′`, effort selections `E` for `g` and `E′` for `g′`, and `σ ∈ [0, 1]`: every
   investment equilibrium `(p, k)` at `g` and every `(p′, k′)` at `g′` satisfy `p ≤ p′`, and `k ≤ k′`
   when either `σ < 1` and `π(σ, ·)` is differentiable on `(0, ∞)`, or `σ = 1` and `p < 1`.

**Formalization Note** "Weakly increasing" is stated for every pair of equilibria at parameter values
`σ < σ′` (`g < g′`); at equal values it is the uniqueness of Proposition 4. The effort selection
changes with `g` (`e(α, σ, g)`), so the two returns carry their own selections. The `σ` part needs no
differentiability. The `g` part of `k∗` does: for `π(σ, e) = σq(e)` with `q` piecewise linear (slopes
`−2` on `[0, 1/4]`, `−1/2` on `[1/4, 5/4]`), `σ = 1/2`, `V = 5/2`, `c = 1`, the effort is `1/4` for
`αg ∈ (1, 4)` and at `p = 1/2` every such `α` is an equilibrium; with `g = 3.9`, `α = 0.3` and
`g′ = 3.95`, `α′ = 1`, `U_V − U_0` is `1.9075 > 1.2375`, and with `µ0 = 0`, `µS = 1` and `F = 1/2` on
`[1.2375, 1.9075]` both `(1/2, 1.9075)` and `(1/2, 1.2375)` are investment equilibria, so `k` falls.
At `σ = 1`, `µS = 1`, off-path beliefs at `p = p′ = 1` give the same failure; at `σ = 1` only `p = 1`
is excluded. Differentiability is Assumption 1's. -/
theorem proposition_5 {V c μ0 μS A : ℝ} {F : ℝ → ℝ}
    (hc : 0 < c) (hcV : c < V)
    (hF : IsInvestmentEnvironment F A μ0 μS) :
    (∀ (g : ℝ) (π : ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ) (σ σ' p k p' k' : ℝ),
      0 < g → IsDetection π → IsEffort π g E →
      σ ∈ Icc (0 : ℝ) 1 → σ' ∈ Icc (0 : ℝ) 1 → σ < σ' →
      IsInvestmentEquilibrium π V c g E F μ0 μS σ p k →
      IsInvestmentEquilibrium π V c g E F μ0 μS σ' p' k' →
      p ≤ p' ∧ k ≤ k') ∧
    (∀ (g g' : ℝ) (π : ℝ → ℝ → ℝ) (E E' : ℝ → ℝ → ℝ) (σ p k p' k' : ℝ),
      0 < g → g < g' → IsDetection π → IsEffort π g E → IsEffort π g' E' →
      σ ∈ Icc (0 : ℝ) 1 →
      IsInvestmentEquilibrium π V c g E F μ0 μS σ p k →
      IsInvestmentEquilibrium π V c g' E' F μ0 μS σ p' k' →
      p ≤ p' ∧ ((σ < 1 → DifferentiableOn ℝ (π σ) (Ioi 0)) → (σ < 1 ∨ p < 1) → k ≤ k')) := by sorry

end StrategicObfuscation.Supplement

