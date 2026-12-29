import Mathlib

namespace NKtLB.Supplement

/-- **The time bound `n^{(log n)^c}`** (for the classes `NTIME[n^{poly(log n)}]`,
`AMTIME[n^{polylog(n)}]`, `SIZE^O[n^{polylog(n)}]`, … of Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), pp.9–13), rounded up:
`n ↦ ⌈n^{(log₂ n)^c}⌉`. A class `C[n^{poly(log n)}]` is the union over `c ∈ ℕ` of `C[qpoly c]`.

**Formalization Note.** Real `log₂` (`Real.logb 2 0 = 0`), real power. -/
noncomputable def qpoly (c : ℕ) (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (Real.logb 2 n ^ c)⌉₊

end NKtLB.Supplement
