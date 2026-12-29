import Mathlib
import Definitions.Def_NKtLB_Machine
import Definitions.Def_NKtLB_prob

namespace NKtLB.Supplement

/-- **`rKt^O_λ(x | y)`, randomized Levin–Kolmogorov complexity** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Definition 14, p.22):
"`rKt^O_λ(x | y) = min_{Π ∈ {0,1}^*, t ∈ ℕ} { |Π| + ⌈log t⌉ : Pr_{r∼{0,1}^t}[Π(y; ε; r) outputs x
within t steps] ≥ λ }`."

**Formalization Note.** `⌈log t⌉ = Nat.clog 2 t`; random string of length `t`; value in `ℕ∞`;
oracle passed to `U` (p.22, "can easily be generalized"). `rKt(x)` is `rKt U ∅ (2/3) x []`. -/
noncomputable def rKt (U : Machine) (O : Set (List Bool)) (lam : ℝ) (x y : List Bool) : ℕ∞ :=
  ⨅ (p : List Bool) (t : ℕ)
    (_ : lam ≤ prob t (fun r => U.HaltsWith O ⟨p, y, [], r⟩ t (bitsSym x))),
    ((p.length + Nat.clog 2 t : ℕ) : ℕ∞)

end NKtLB.Supplement
