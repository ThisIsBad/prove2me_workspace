import Mathlib
import Definitions.Def_NKtLB_Machine

namespace NKtLB.Supplement

/-- **`K^{t,O}(x | y; r)`, `t`-time-bounded Kolmogorov complexity** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Definition 11, p.22):
"`K^{t,O}(x | y; r) ≜ min_{Π ∈ {0,1}^*} { |Π| : Π^O(y; ε; r) outputs x within t steps }`.
We define `K^{t,O}(x | y)` as `K^{t,O}(x | y; ε)`, and `K^{t,O}(x)` as `K^{t,O}(x | ε)`."

The universal machine `U`, with the program `p` on its input tape, `y` on the auxiliary tape, an
empty guess tape, `r` on the randomness tape and oracle `O`, halts within `t` steps with output `x`.

**Formalization Note.** Value in `ℕ∞` (`⊤` when no program qualifies), as the base `nKtime`.
The unrelativized measure is `O = ∅`. -/
noncomputable def Ktime (U : Machine) (O : Set (List Bool)) (t : ℕ) (x y r : List Bool) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : U.HaltsWith O ⟨p, y, [], r⟩ t (bitsSym x)), (p.length : ℕ∞)

end NKtLB.Supplement
