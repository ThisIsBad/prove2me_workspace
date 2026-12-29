import Mathlib

namespace NKtLB

/-- **The lengths `N_i` of Algorithm 1** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Algorithm 1, p.75, lines 2, 7, 9–11):
`N₁ := n`, `θ₁ := γn`, `γ′ := (γ + 1/2)/2`, and for `i ≥ 2`
`m_{i,1} := ⌈γ′n/γ⌉`, `m_{i,2} := ⌈γ′θ_{i−1}/γ⌉`, `N_i := m_{i,1} + m_{i,2}`, `θ_i := γN_i`.

**Formalization Note.** `N_0 := n` is a placeholder (the algorithm has no `N_0`). -/
noncomputable def alg1N (γ : ℝ) (n : ℕ) : ℕ → ℕ
  | 0 => n
  | 1 => n
  | i + 2 => ⌈(γ + 1 / 2) / 2 * n / γ⌉₊ + ⌈(γ + 1 / 2) / 2 * (γ * alg1N γ n (i + 1)) / γ⌉₊

end NKtLB
