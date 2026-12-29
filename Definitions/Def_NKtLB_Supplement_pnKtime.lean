import Mathlib
import Definitions.Def_NKtLB_nKtime
import Definitions.Def_NKtLB_prob

namespace NKtLB.Supplement

/-- **`pnK^t_λ(x | y)`, probabilistic nondeterministic `t`-time-bounded Kolmogorov complexity** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026),
Definition 21, p.24), in its "equivalently" form: "`pnK^t_λ(x | y) ≜ min { s ∈ ℕ : Pr_{r∼{0,1}^t}
[nK^t(x | y; r) ≤ s] ≥ λ }`."

**Formalization Note.** The inner measure is the base `nKtime U O ⊤ t x y r` (Definition 17, no
query bound). Value in `ℕ∞`. -/
noncomputable def pnKtime (U : Machine) (O : Set (List Bool)) (lam : ℝ) (t : ℕ) (x y : List Bool) :
    ℕ∞ :=
  ⨅ (s : ℕ) (_ : lam ≤ prob t (fun r => nKtime U O ⊤ t x y r ≤ (s : ℕ∞))), (s : ℕ∞)

end NKtLB.Supplement
