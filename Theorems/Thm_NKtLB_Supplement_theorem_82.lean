import Mathlib
import Definitions.Def_NKtLB_IsValidUniversal
import Definitions.Def_NKtLB_Supplement_rnKt
import Definitions.Def_NKtLB_toEReal
import Definitions.Def_NKtLB_tupleEnc
import Definitions.Def_NKtLB_Supplement_NP
import Definitions.Def_NKtLB_Supplement_BPEXPPar
import Definitions.Def_NKtLB_Supplement_NPpoly
import Definitions.Def_NKtLB_Supplement_coNPpoly

namespace NKtLB.Supplement

/-- **Theorem 82 (SoI for rnKt ⇒ `BPEXP^{∥NP} ⊆ NP/poly ∩ coNP/poly`)** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Theorem 82, p.53):
"Assume that rnKt satisfies symmetry of information with logarithmic error, i.e., there exists a
constant `c > 0` such that for all strings `x, y`,
`rnKt(x, y) ≥ rnKt(x) + rnKt(y | x) − c log(|x| + |y|)`. (16)
Then `BPEXP^{∥NP} ⊆ NP/poly ∩ coNP/poly`."

**Formalization Note.** For every valid universal machine `U`. The hypothesis is ((16)) for all
strings `x, y` of any lengths with `|x| + |y| ≥ N` for some `N`: for `|x| + |y| ≤ 1` the printed error
`c log(|x| + |y|)` is `0` or undefined and ((16)) would demand exact additivity on the empty and
one-bit strings, which "logarithmic error" does not intend; the printed hypothesis is the case
`N = 0`. `rnKt` is `rnKt_{2/3}`;
`BPEXP^{∥NP} = ⋃_{A ∈ NP} BPEXP^{∥A}` (non-adaptive queries). -/
theorem theorem_82 (U : Machine) (code : Machine → List Bool) (hU : IsValidUniversal U code) :
    (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ x y : List Bool, N ≤ x.length + y.length →
      toEReal (rnKt U ∅ (2 / 3) x []) + toEReal (rnKt U ∅ (2 / 3) y x)
          - ((c * Real.logb 2 (x.length + y.length) : ℝ) : EReal)
        ≤ toEReal (rnKt U ∅ (2 / 3) (tupleEnc [x, y]) [])) →
      {L | ∃ A ∈ NP, L ∈ BPEXPPar A} ⊆ NPpoly ∩ coNPpoly := by sorry

end NKtLB.Supplement

