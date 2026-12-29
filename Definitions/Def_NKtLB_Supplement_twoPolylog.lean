import Mathlib

namespace NKtLB.Supplement

/-- **The time bound `2^{log^d n}`** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Theorem 59, p.39 and Theorem 65, p.43: "`UNSAT ∉
AMTIME[2^{log^d n}]` for any `d ≥ 1`"), rounded up: `n ↦ ⌈2^{(log₂ n)^d}⌉` for a real `d`.

**Formalization Note.** Real `log₂` and real powers; at `n = 0` the bound is `1`. -/
noncomputable def twoPolylog (d : ℝ) (n : ℕ) : ℕ := ⌈(2 : ℝ) ^ (Real.logb 2 n ^ d)⌉₊

end NKtLB.Supplement
