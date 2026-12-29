import Mathlib
import Definitions.Def_NKtLB_NondetOutputs
import Definitions.Def_NKtLB_prob

namespace NKtLB.Supplement

/-- **`rnK^t_λ(x | y)`, randomized nondeterministic `t`-time-bounded Kolmogorov complexity** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026),
Definition 19, p.23): "`rnK^t_λ(x | y) ≜ min_{Π ∈ {0,1}^*} { |Π| : Pr_{r∼{0,1}^t}[∀w ∈ {0,1}^t,
Π(y; w; r) outputs x or ⊥ in t steps; ∃w ∈ {0,1}^t, Π(y; w; r) outputs x in t steps] ≥ λ }`."

**Formalization Note.** The event inside the probability is the base `NondetOutputs U O ⊤ p y r t x`
(no query bound). Random string of length `t`. Value in `ℕ∞`. -/
noncomputable def rnKtime (U : Machine) (O : Set (List Bool)) (lam : ℝ) (t : ℕ) (x y : List Bool) :
    ℕ∞ :=
  ⨅ (p : List Bool) (_ : lam ≤ prob t (fun r => NondetOutputs U O ⊤ p y r t x)), (p.length : ℕ∞)

end NKtLB.Supplement
