import Mathlib
import Definitions.Def_NKtLB_Supplement_Kt
import Definitions.Def_NKtLB_pairEnc

namespace NKtLB.Supplement

/-- **MKtP** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), §3.4, p.24): "We let MKtP denote the set of input pairs `(x, 1^s)` such that
`x ∈ {0,1}^*` and `Kt(x) ≤ s`." As a language: the encodings `pairEnc x s` with `Kt(x) ≤ s`.

**Formalization Note.** Same pair encoding as the base `MnKtP`; `Kt` unrelativized, relative to `U`. -/
def MKtP (U : Machine) : Set (List Bool) :=
  {z | ∃ (x : List Bool) (s : ℕ), z = pairEnc x s ∧ Kt U ∅ x [] [] ≤ s}

end NKtLB.Supplement
