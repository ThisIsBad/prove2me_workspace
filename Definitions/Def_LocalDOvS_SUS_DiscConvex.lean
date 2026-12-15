import Mathlib

namespace LocalDOvS.SUS

/-- Discrete convexity of `f` on `[N] = {1, …, N}` (Zhang–Zheng–Lavaei, arXiv:2012.02427v2, §3,
p.11, Assumption 1 in dimension one): the discrete midpoint convexity property
`f(x + 1) + f(x − 1) ≥ 2 f(x)` for all `x ∈ {2, …, N − 1}`.

**Formalization Note.** Points are natural numbers; only the values of `f` on `{1, …, N}` enter.
The range `x ∈ {2, …, N − 1}` is written `2 ≤ x` and `x + 1 ≤ N`, so no natural-number
subtraction occurs in the range (and `x − 1 ≥ 1` inside it). -/
def DiscConvex (N : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ x : ℕ, 2 ≤ x → x + 1 ≤ N → 2 * f x ≤ f (x + 1) + f (x - 1)

end LocalDOvS.SUS
