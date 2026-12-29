import Mathlib

namespace StrategicObfuscation.Supplement

/-- **The expected payoff `U_V` of an applicant with a good idea, eq. (9).**
Figueroa & Lemus, *The Benefit of the Doubt: Decision Making under Strategic Obfuscation*,
SSRN 3840423 (version of April 4, 2022), Definition 2, eq. (9), p.15 (PDF p.15):
`U_V(p) = gπ(σ, 0) + g(1 − π(σ, 0))α∗`.

An applicant with a good idea does not obfuscate; the reviewer certifies the idea with probability
`π(σ, 0)` and it is then funded, and an uncertified proposal is funded with probability `α`.

**Formalization Note** As for `applicantPayoffBad`, the payoff is a function of the equilibrium
funding probability `α` rather than of the prior `p`. -/
def applicantPayoffGood (π : ℝ → ℝ → ℝ) (g σ α : ℝ) : ℝ :=
  g * π σ 0 + g * (1 - π σ 0) * α

end StrategicObfuscation.Supplement
