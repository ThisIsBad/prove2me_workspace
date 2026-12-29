import Mathlib
import Definitions.Def_NKtLB_NondetOutputs

namespace NKtLB

/-- **`nKt^O(x | y; r)`, nondeterministic Levin–Kolmogorov complexity** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Definition 18,
p.23): `nKt(x | y; r) = min_{Π ∈ {0,1}^*, t ∈ ℕ} { |Π| + ⌈log t⌉ : ∀w ∈ {0,1}^t, Π(y; w; r)
outputs x or ⊥ in t steps; ∃w ∈ {0,1}^t, Π(y; w; r) outputs x in t steps }`.
"We define `nKt(x | y)` as `nKt(x | y; ε)`, and `nKt(x)` as `nKt(x | ε)`."

**Formalization Note.** `⌈log t⌉` is `Nat.clog 2 t` (`0` for `t ≤ 1`). Value in `ℕ∞`. `nKt(x)` is
`nKt U ∅ ⊤ x [] []`. -/
noncomputable def nKt (U : Machine) (O : Set (List Bool)) (ℓ : ℕ∞) (x y r : List Bool) : ℕ∞ :=
  ⨅ (p : List Bool) (t : ℕ) (_ : NondetOutputs U O ℓ p y r t x),
    ((p.length + Nat.clog 2 t : ℕ) : ℕ∞)

end NKtLB
