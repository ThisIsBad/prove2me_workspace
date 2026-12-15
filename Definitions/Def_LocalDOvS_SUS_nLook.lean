import Mathlib
import Definitions.Def_LocalDOvS_SUS_alphaSUS

open scoped NNReal

namespace LocalDOvS.SUS

/-- The per-point sample size of a test at active-set size `M` (Zhang–Zheng–Lavaei,
arXiv:2012.02427v2, Algorithm 2, lines 7–8, p.15, and `n(|S_k|)` in the proof of Lemma EC.6,
p.ec11): `n(M) := ⌈12800 σ² log(2/α) / (M² ε²)⌉`, the least `n` with
`h(n, σ, α) ≤ M · ε / 80`.

**Formalization Note.** `α = alphaSUS N δ`, so `log(2/α) = log(4N²/δ)`; the paper prints
`log(4 T_max/δ)` with `T_max = N`. Natural-number ceiling `⌈·⌉₊`. -/
noncomputable def nLook (N : ℕ) (σ : ℝ≥0) (ε δ : ℝ) (M : ℕ) : ℕ :=
  ⌈12800 * (σ : ℝ) ^ 2 * Real.log (2 / alphaSUS N δ) / ((M : ℝ) ^ 2 * ε ^ 2)⌉₊

end LocalDOvS.SUS
