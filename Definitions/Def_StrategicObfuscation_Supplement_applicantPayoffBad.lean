import Mathlib

namespace StrategicObfuscation.Supplement

/-- **The expected payoff `U_0` of an applicant with a bad idea, eq. (8).**
Figueroa & Lemus, *The Benefit of the Doubt: Decision Making under Strategic Obfuscation*,
SSRN 3840423 (version of April 4, 2022), Definition 2, eq. (8), p.15 (PDF p.15):
`U_0(p) = α∗(1 − π(σ, e∗))g − e∗`.

At an equilibrium `(e, α, Q)` of the game, an applicant with a bad idea obfuscates with effort `e`,
is not caught with probability `1 − π(σ, e)`, is then funded with probability `α` and earns the
private return `g`, and pays the effort cost `C(e) = e`.

**Formalization Note** The paper writes `U_0(p)` as a function of the prior `p`; the equilibrium of
the game at `p` need not be unique (at `pV = c`), so the payoff is a function of the equilibrium
pair `(e, α)`, and every statement quantifies over the equilibria at `p`. -/
def applicantPayoffBad (π : ℝ → ℝ → ℝ) (g σ e α : ℝ) : ℝ :=
  α * (1 - π σ e) * g - e

end StrategicObfuscation.Supplement
