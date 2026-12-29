import Mathlib
import Definitions.Def_NKtLB_Supplement_Ktime
import Definitions.Def_NKtLB_prob

namespace NKtLB.Supplement

/-- **`pK^t_λ(x | y)`, probabilistic `t`-time-bounded Kolmogorov complexity** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Definition 15,
p.23), in its "equivalently" form: "`pK^t_λ(x | y) ≜ min { s ∈ ℕ : Pr_{r∼{0,1}^t}[K^t(x | y; r) ≤ s]
≥ λ }`."

**Formalization Note.** The inner measure is `Ktime` (Definition 11) with the same oracle. Value in
`ℕ∞` (`⊤` when no `s` qualifies). The first form of Definition 15 writes `∃Π ∈ {0,1}^s`; the paper
states the two forms are equivalent, and the second (`≤ s`) is used here, as in Definition 21. -/
noncomputable def pKtime (U : Machine) (O : Set (List Bool)) (lam : ℝ) (t : ℕ) (x y : List Bool) :
    ℕ∞ :=
  ⨅ (s : ℕ) (_ : lam ≤ prob t (fun r => Ktime U O t x y r ≤ (s : ℕ∞))), (s : ℕ∞)

end NKtLB.Supplement
