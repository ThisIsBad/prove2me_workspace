import Mathlib

namespace StrategicObfuscation

/-- **The sponsor's expected payoff `u_S`.**
Figueroa & Lemus, *The Benefit of the Doubt: Decision Making under Strategic Obfuscation*,
SSRN 3840423 (version of April 4, 2022), §3.1, display before Proposition 2, p.13 (PDF p.13):
`u_S = p π(σ, 0)(V - c) + α [p (1 - π(σ, 0))(V - c) - (1 - p)(1 - π(σ, e)) c]`. -/
def sponsorPayoff (π : ℝ → ℝ → ℝ) (V c p σ α e : ℝ) : ℝ :=
  p * π σ 0 * (V - c) + α * (p * (1 - π σ 0) * (V - c) - (1 - p) * (1 - π σ e) * c)

end StrategicObfuscation
