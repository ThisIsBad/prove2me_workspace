import Mathlib

namespace NKtLB

/-- **The time bound `2^{εn}`** of Theorem 8 (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), p.12), rounded up to a natural number:
`n ↦ ⌈2^{ε n}⌉`. -/
noncomputable def expBound (ε : ℝ) (n : ℕ) : ℕ := ⌈(2 : ℝ) ^ (ε * n)⌉₊

end NKtLB
