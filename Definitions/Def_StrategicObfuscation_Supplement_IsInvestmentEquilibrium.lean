import Mathlib
import Definitions.Def_StrategicObfuscation_IsEquilibrium
import Definitions.Def_StrategicObfuscation_Supplement_applicantPayoffBad
import Definitions.Def_StrategicObfuscation_Supplement_applicantPayoffGood

namespace StrategicObfuscation.Supplement

/-- **An investment equilibrium `(p∗, k∗)`, Definition 2.**
Figueroa & Lemus, *The Benefit of the Doubt: Decision Making under Strategic Obfuscation*,
SSRN 3840423 (version of April 4, 2022), Definition 2 and eqs. (6)–(9), p.15 (PDF p.15).

`(p, k)` is an investment equilibrium at resources `σ` when, for some equilibrium `(e, α, Q)` of the
game at prior `p` (Definition 1, with the effort selection `E`):
1. the proportion of good ideas is `p = F(k)µS + (1 − F(k))µ0` (6);
2. the indifferent type is `k = (µS − µ0)[U_V − U_0]` (7), with `U_0`, `U_V` of (8), (9) evaluated
   at `(e, α)`; applicants with cost at most `k` invest.

**Formalization Note** The paper writes `U_V(p∗) − U_0(p∗)` as a function of `p∗`. The equilibrium
of the game at a given prior need not be unique (at `pV = c`, and at `σ = 1` where a report can be
off path), so the equilibrium of the game is quantified existentially: `(p, k)` is an investment
equilibrium if (6) and (7) hold at some equilibrium of the game at `p`. The return `g` enters
`U_0`, `U_V` explicitly; the theorems tie it to `E` through `IsEffort π g E`. -/
def IsInvestmentEquilibrium (π : ℝ → ℝ → ℝ) (V c g : ℝ) (E : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (μ0 μS σ p k : ℝ) : Prop :=
  ∃ e α Q : ℝ, IsEquilibrium π V c p E σ e α Q ∧
    p = F k * μS + (1 - F k) * μ0 ∧
    k = (μS - μ0) * (applicantPayoffGood π g σ α - applicantPayoffBad π g σ e α)

end StrategicObfuscation.Supplement
