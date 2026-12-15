import Mathlib

namespace LocalDOvS.SUS

/-- The confidence parameter `α := δ/(2 T_max)` of the corrected shrinking uniform sampling
algorithm, with `T_max := N²` (Zhang–Zheng–Lavaei, arXiv:2012.02427v2, Algorithm 2, lines 2 and
6, p.15, which print `T_max ← N`).

**Formalization Note (correction).** The printed `T_max = N` does not pay for the union bound of
the proof: one test per active-set size touches up to `N` points at up to `N − 1` sizes, so
`T_max = N²` is used; then `log(2/α) = log(4N²/δ)`. -/
noncomputable def alphaSUS (N : ℕ) (δ : ℝ) : ℝ :=
  δ / (2 * (N : ℝ) ^ 2)

end LocalDOvS.SUS
