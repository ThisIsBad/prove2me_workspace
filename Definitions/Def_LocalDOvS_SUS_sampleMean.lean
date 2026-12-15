import Mathlib

namespace LocalDOvS.SUS

/-- The empirical mean `F̂_n(x) := (1/n) Σ_{j=1}^n F(x, ξ_{x,j})` of the first `n` outputs of
decision `x` (Zhang–Zheng–Lavaei, arXiv:2012.02427v2, §1.2, p.7), where `D x j` is the
`(j + 1)`-th output of `x`.

**Formalization Note.** Outputs are 0-indexed (`j < n`). At `n = 0` the value is `0`; the
algorithm uses only `n ≥ 1`. -/
noncomputable def sampleMean (D : ℕ → ℕ → ℝ) (x n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range n, D x j) / n

end LocalDOvS.SUS
