import Mathlib
import Definitions.Def_NKtLB_Machine

namespace NKtLB

/-- **`K^t_M(x)`, Kolmogorov complexity with respect to a machine** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), §3.2, p.21): "For a
machine `M`, time bound `t`, and string `x`, we let `K^t_M(x)` be the minimum length of a string
`p ∈ {0,1}^*` such that `M` outputs `x` on input string `p` when running for at most `t` steps."

**Formalization Note.** `p` is on the input tape, the auxiliary, guess and randomness tapes are
empty and the oracle is `∅`. The value is in `ℕ∞`: `⊤` when no such `p` exists. -/
noncomputable def KMachine (M : Machine) (t : ℕ) (x : List Bool) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : M.HaltsWith ∅ ⟨p, [], [], []⟩ t (bitsSym x)), (p.length : ℕ∞)

end NKtLB
