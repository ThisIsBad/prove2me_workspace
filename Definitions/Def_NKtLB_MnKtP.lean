import Mathlib
import Definitions.Def_NKtLB_nKt
import Definitions.Def_NKtLB_pairEnc

namespace NKtLB

/-- **MnKtP** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), §1.2.4, p.12): "Given `(x, 1^s)`, where `x ∈ {0,1}^*` and `s ∈ ℕ`, decide
whether `nKt(x) ≤ s` ("yes" case) or `nKt(x) > s` ("no" case)." As a language: the encodings
`pairEnc x s` with `nKt(x) ≤ s`; strings that encode no pair are not in it.

**Formalization Note.** `nKt(x)` is unrelativized (`O = ∅`, no query bound), with empty auxiliary
and randomness strings, relative to the universal machine `U`. -/
def MnKtP (U : Machine) : Set (List Bool) :=
  {z | ∃ (x : List Bool) (s : ℕ), z = pairEnc x s ∧ nKt U ∅ ⊤ x [] [] ≤ s}

end NKtLB
