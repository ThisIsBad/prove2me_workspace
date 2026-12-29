import Mathlib
import Definitions.Def_NKtLB_Supplement_Kt
import Definitions.Def_NKtLB_prob

namespace NKtLB.Supplement

/-- **`pKt_λ(x | y)`, probabilistic Levin–Kolmogorov complexity** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Definition 16, p.23):
"`pKt_λ(x | y) ≜ min { s ∈ ℕ : Pr_{r∼{0,1}^{2^s}}[Kt(x | y; r) ≤ s] ≥ λ }`."

**Formalization Note.** The random string has length `2^s`, as printed. Inner measure `Kt`
(Definition 12) with the same oracle. Value in `ℕ∞`. -/
noncomputable def pKt (U : Machine) (O : Set (List Bool)) (lam : ℝ) (x y : List Bool) : ℕ∞ :=
  ⨅ (s : ℕ) (_ : lam ≤ prob (2 ^ s) (fun r => Kt U O x y r ≤ (s : ℕ∞))), (s : ℕ∞)

end NKtLB.Supplement
