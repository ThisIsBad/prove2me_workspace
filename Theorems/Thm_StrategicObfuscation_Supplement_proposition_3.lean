import Mathlib
import Definitions.Def_StrategicObfuscation_IsDetection
import Definitions.Def_StrategicObfuscation_IsEffort
import Definitions.Def_StrategicObfuscation_IsEquilibrium
import Definitions.Def_StrategicObfuscation_Supplement_applicantPayoffBad
import Definitions.Def_StrategicObfuscation_Supplement_applicantPayoffGood

open Set

namespace StrategicObfuscation.Supplement

/-- **Proposition 3: `U_V − U_0` is weakly decreasing in the prior `p`.**
Figueroa & Lemus, *The Benefit of the Doubt: Decision Making under Strategic Obfuscation*,
SSRN 3840423 (version of April 4, 2022), Proposition 3, p.15 (PDF p.15); proof p.28 (PDF p.28).

Fix `σ ∈ [0, 1]`. For priors `0 ≤ p < p′ ≤ 1`, every equilibrium `(e, α, Q)` of the game at `p` and
every equilibrium `(e′, α′, Q′)` at `p′` satisfy
`U_V(α′) − U_0(e′, α′) ≤ U_V(α) − U_0(e, α)`. Moreover, for `σ < 1` and `π(σ, ·)` differentiable
on `(0, ∞)`, all equilibria at the same prior give the same difference, so `U_V(p) − U_0(p)` is a
well-defined function of `p`, as the paper's notation presumes.

**Formalization Note** The equilibrium of the game at a given `p` need not be unique, so "weakly
decreasing in `p`" is stated for every pair of equilibria at `p < p′`; this needs no
differentiability (the paper's envelope argument is one proof route). Equality at the same prior is
a separate clause, because it fails without its hypotheses: for a kinked `π(σ, ·)` (the paper's own
example class `σq(e)` with a piecewise-linear `q`) the effort is constant on an interval of `α`, and
at a prior where that effort makes the sponsor indifferent every such `α` is an equilibrium, with
different differences `g π(σ,0) + gα(π(σ,e) − π(σ,0)) + e`; at `σ = p = 1` the report is off path and
`(0, 0, 0)` and `(e(1,1), 1, 1)` are both equilibria. Differentiability is Assumption 1's (it writes
`∂²π/∂σ∂e`). -/
theorem proposition_3 {V c g : ℝ} {π : ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hcV : c < V) (hg : 0 < g)
    (hπ : IsDetection π) (hE : IsEffort π g E) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    (∀ p p' e α Q e' α' Q' : ℝ, 0 ≤ p → p < p' → p' ≤ 1 →
      IsEquilibrium π V c p E σ e α Q → IsEquilibrium π V c p' E σ e' α' Q' →
      applicantPayoffGood π g σ α' - applicantPayoffBad π g σ e' α' ≤
        applicantPayoffGood π g σ α - applicantPayoffBad π g σ e α) ∧
    (σ < 1 → DifferentiableOn ℝ (π σ) (Ioi 0) →
      ∀ p e α Q e' α' Q' : ℝ, 0 ≤ p → p ≤ 1 →
      IsEquilibrium π V c p E σ e α Q → IsEquilibrium π V c p E σ e' α' Q' →
      applicantPayoffGood π g σ α' - applicantPayoffBad π g σ e' α' =
        applicantPayoffGood π g σ α - applicantPayoffBad π g σ e α) := by sorry

end StrategicObfuscation.Supplement

