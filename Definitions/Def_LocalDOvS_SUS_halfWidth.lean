import Mathlib

open scoped NNReal

namespace LocalDOvS.SUS

/-- The confidence half-width `h(n, σ, α) := √(2σ²/n · log(2/α))` (Zhang–Zheng–Lavaei,
arXiv:2012.02427v2, §3.1, p.13), which makes `[F̂_n(x) − h, F̂_n(x) + h]` a `(1 − α)` confidence
interval for `f(x)` from `n` independent simulations by Hoeffding's inequality.

**Formalization Note.** At `n = 0` the formula divides by zero and Lean returns `0`; the
algorithm of this mission only evaluates it at sample sizes `n ≥ 1`. -/
noncomputable def halfWidth (σ : ℝ≥0) (α : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (2 * (σ : ℝ) ^ 2 / n * Real.log (2 / α))

end LocalDOvS.SUS
