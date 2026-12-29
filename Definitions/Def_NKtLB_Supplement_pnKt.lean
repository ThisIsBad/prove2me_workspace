import Mathlib
import Definitions.Def_NKtLB_nKt
import Definitions.Def_NKtLB_prob

namespace NKtLB.Supplement

/-- **`pnKt_λ(x | y)`, probabilistic nondeterministic Levin–Kolmogorov complexity** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026),
Definition 22, p.24): "`pnKt_λ(x | y) ≜ min { s ∈ ℕ : Pr_{r∼{0,1}^{2^s}}[nKt(x | y; r) ≤ s] ≥ λ }`."

**Formalization Note.** Random string of length `2^s`, as printed; inner measure the base
`nKt U O ⊤ x y r` (Definition 18, no query bound). Value in `ℕ∞`. -/
noncomputable def pnKt (U : Machine) (O : Set (List Bool)) (lam : ℝ) (x y : List Bool) : ℕ∞ :=
  ⨅ (s : ℕ) (_ : lam ≤ prob (2 ^ s) (fun r => nKt U O ⊤ x y r ≤ (s : ℕ∞))), (s : ℕ∞)

end NKtLB.Supplement
