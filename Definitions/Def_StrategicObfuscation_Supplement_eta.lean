import Mathlib

namespace StrategicObfuscation.Supplement

/-- **The ratio `η(e)` of remaining budget to uncertified proposals, eq. (13).**
Figueroa & Lemus, *The Benefit of the Doubt: Decision Making under Strategic Obfuscation*,
SSRN 3840423 (version of April 4, 2022), §5, eq. (13), p.19 (PDF p.19):
`η(e∗_C) ≡ (λ − pπ(σ, 0)) / (1 − pπ(σ, 0) − (1 − p)π(σ, e∗_C))`.

The budget funds a fraction `λ` (`lam`) of the proposals; certified proposals, a fraction
`pπ(σ, 0)`, are funded first, and `1 − pπ(σ, 0) − (1 − p)π(σ, e)` proposals remain uncertified when
bad ideas obfuscate with effort `e`.

**Formalization Note** Lean's division gives `0` when the denominator vanishes, which happens only
when no proposal is uncertified (`σ = 1`, `e = 0`, or `p = 1` and `π(σ, e) = 1`). The effective
share `competitiveShare` handles that case separately; Proposition 7 uses `η` only at `σ < 1`, where
the denominator is positive. -/
noncomputable def eta (π : ℝ → ℝ → ℝ) (p σ lam e : ℝ) : ℝ :=
  (lam - p * π σ 0) / (1 - p * π σ 0 - (1 - p) * π σ e)

end StrategicObfuscation.Supplement
