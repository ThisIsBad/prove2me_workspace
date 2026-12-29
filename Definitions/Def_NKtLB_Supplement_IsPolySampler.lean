import Mathlib
import Definitions.Def_NKtLB_Machine
import Definitions.Def_NKtLB_tupleEnc

namespace NKtLB.Supplement

/-- **Polynomial-time samplable distribution families over `{0,1}^n × {0,1}^n`** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Theorems 56
and 58, pp.37–38: "every polynomial-time samplable distribution family `{D_n}_{n∈ℕ}` supported over
`{0,1}^n × {0,1}^n`"; standard, not defined in the paper). `IsPolySampler A q`: on input `1^n` and any
random string `r ∈ {0,1}^{n^q + q}` (randomness tape), the machine `A` halts within `n^q + q` steps and
outputs the encoded pair `tupleEnc [x, y]` of two strings `x, y ∈ {0,1}^n`. The family `D_n` is the
distribution of this output for uniform `r` (`sampProb`). -/
def IsPolySampler (A : Machine) (q : ℕ) : Prop :=
  ∀ (n : ℕ) (r : List Bool), r.length = n ^ q + q → ∃ x y : List Bool, x.length = n ∧ y.length = n ∧
    A.HaltsWith ∅ ⟨List.replicate n true, [], [], r⟩ (n ^ q + q) (bitsSym (tupleEnc [x, y]))

end NKtLB.Supplement
