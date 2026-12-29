import Mathlib
import Definitions.Def_NKtLB_IsValidUniversal
import Definitions.Def_NKtLB_nKt
import Definitions.Def_NKtLB_toEReal
import Definitions.Def_NKtLB_tupleEnc
import Definitions.Def_NKtLB_Supplement_NP
import Definitions.Def_NKtLB_Supplement_EXPPar
import Definitions.Def_NKtLB_Supplement_NPpoly
import Definitions.Def_NKtLB_Supplement_coNPpoly

namespace NKtLB.Supplement

/-- **Theorem 80 (SoI for nKt ⇒ `EXP^{∥NP} ⊆ NP/poly ∩ coNP/poly`)** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Theorem 80, p.51):
"Assume that nKt satisfies symmetry of information with logarithmic error, i.e., there exists a
constant `c > 0` such that for all strings `x, y`,
`nKt(x, y) ≥ nKt(x) + nKt(y | x) − c log(|x| + |y|)`. (12)
Then `EXP^{∥NP} ⊆ NP/poly ∩ coNP/poly`."

**Formalization Note.** For every valid universal machine `U`. The hypothesis is ((12)) for all
strings `x, y` of any lengths with `|x| + |y| ≥ N` for some `N`: for `|x| + |y| ≤ 1` the printed error
`c log(|x| + |y|)` is `0` or undefined and ((12)) would demand exact additivity on the empty and
one-bit strings, which "logarithmic error" does not intend; the printed hypothesis is the case
`N = 0`. `nKt` is the base `nKt` with `O = ∅`;
`EXP^{∥NP} = ⋃_{A ∈ NP} EXP^{∥A}` (non-adaptive queries). -/
theorem theorem_80 (U : Machine) (code : Machine → List Bool) (hU : IsValidUniversal U code) :
    (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ x y : List Bool, N ≤ x.length + y.length →
      toEReal (nKt U ∅ ⊤ x [] []) + toEReal (nKt U ∅ ⊤ y x [])
          - ((c * Real.logb 2 (x.length + y.length) : ℝ) : EReal)
        ≤ toEReal (nKt U ∅ ⊤ (tupleEnc [x, y]) [] [])) →
      {L | ∃ A ∈ NP, L ∈ EXPPar A} ⊆ NPpoly ∩ coNPpoly := by sorry

end NKtLB.Supplement

