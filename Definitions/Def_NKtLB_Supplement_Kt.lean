import Mathlib
import Definitions.Def_NKtLB_Machine

namespace NKtLB.Supplement

/-- **`Kt^O(x | y; r)`, Levin–Kolmogorov complexity** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Definition 12, p.22):
"`Kt^O(x | y; r) ≜ min_{Π ∈ {0,1}^*, t ∈ ℕ} { |Π| + ⌈log t⌉ : Π^O(y; ε; r) outputs x within t steps }`.
We define `Kt^O(x | y)` as `Kt^O(x | y; ε)`, and `Kt^O(x)` as `Kt^O(x | ε)`."

**Formalization Note.** `⌈log t⌉` is `Nat.clog 2 t`, as in the base `nKt`. Value in `ℕ∞`. The
unrelativized `Kt(x)` is `Kt U ∅ x [] []`. -/
noncomputable def Kt (U : Machine) (O : Set (List Bool)) (x y r : List Bool) : ℕ∞ :=
  ⨅ (p : List Bool) (t : ℕ) (_ : U.HaltsWith O ⟨p, y, [], r⟩ t (bitsSym x)),
    ((p.length + Nat.clog 2 t : ℕ) : ℕ∞)

end NKtLB.Supplement
