import Mathlib

namespace LightTailBandit

/-- **The inflated bonus (6)** (arXiv:2206.02969v6, Theorem 5, eq. (6), p.19):
`rad(n) = σ √(ln T / n) · max{ √(η₁ T / (n K)), √η₂ }`.

Here `σ` is the noise parameter, `η₁, η₂` are tuning parameters, `T` the horizon, `K` the number
of arms and `n` the number of pulls of the arm. The logarithm is natural.

**Formalization Note.** The mission only evaluates `rad` at `n ≥ 1` (at `n = 0` Lean's `x / 0 = 0`
would give `0`; UCB treats unpulled arms by a separate clause and SE evaluates `rad (n+1)`). -/
noncomputable def rad (σ η₁ η₂ : ℝ) (T K n : ℕ) : ℝ :=
  σ * Real.sqrt (Real.log T / n) * max (Real.sqrt (η₁ * T / (n * K))) (Real.sqrt η₂)

end LightTailBandit
