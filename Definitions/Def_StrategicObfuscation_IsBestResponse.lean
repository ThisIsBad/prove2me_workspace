import Mathlib

namespace StrategicObfuscation

/-- **The applicant's best response (1).**
Figueroa & Lemus, *The Benefit of the Doubt: Decision Making under Strategic Obfuscation*,
SSRN 3840423 (version of April 4, 2022), eq. (1), p.10 (PDF p.10).

`e` is a best response of an applicant with a bad idea when `e ≥ 0` maximizes
`α · g · (1 - π(σ, e')) - e'` over `e' ≥ 0`, where `α` is the funding probability of an uncertified
proposal, `g` the applicant's private return and the effort cost is `C(e) = e`.

**Formalization Note** This is membership in the argmax of (1); it does not assert that a maximizer
exists. -/
def IsBestResponse (π : ℝ → ℝ → ℝ) (g α σ e : ℝ) : Prop :=
  0 ≤ e ∧ ∀ e', 0 ≤ e' → α * g * (1 - π σ e') - e' ≤ α * g * (1 - π σ e) - e

end StrategicObfuscation
