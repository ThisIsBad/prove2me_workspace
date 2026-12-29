import Mathlib
import Definitions.Def_NKtLB_NondetOutputs
import Definitions.Def_NKtLB_prob

namespace NKtLB.Supplement

/-- **`rnKt_λ(x | y)`, randomized nondeterministic Levin–Kolmogorov complexity** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026),
Definition 20, p.23): "`rnKt_λ(x | y) ≜ min_{Π ∈ {0,1}^*, t ∈ ℕ} { |Π| + ⌈log t⌉ : Pr_{r∼{0,1}^t}[∀w ∈
{0,1}^t, Π(y; w; r) outputs x or ⊥ in t steps; ∃w ∈ {0,1}^t, Π(y; w; r) outputs x in t steps] ≥ λ }`."

**Formalization Note.** `⌈log t⌉ = Nat.clog 2 t`; event `NondetOutputs U O ⊤ p y r t x`; random
string of length `t`; value in `ℕ∞`; oracle passed to `U`. `rnKt(x)` is `rnKt U ∅ (2/3) x []`. -/
noncomputable def rnKt (U : Machine) (O : Set (List Bool)) (lam : ℝ) (x y : List Bool) : ℕ∞ :=
  ⨅ (p : List Bool) (t : ℕ) (_ : lam ≤ prob t (fun r => NondetOutputs U O ⊤ p y r t x)),
    ((p.length + Nat.clog 2 t : ℕ) : ℕ∞)

end NKtLB.Supplement
