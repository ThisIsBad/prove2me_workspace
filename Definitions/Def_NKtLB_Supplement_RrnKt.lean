import Mathlib
import Definitions.Def_NKtLB_Supplement_rnKt
import Definitions.Def_NKtLB_toEReal

namespace NKtLB.Supplement

/-- **`R_{rnKt}[s]`** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), §1.2.4, p.12): "Similarly to `R_{nKt}[s]`, we can also consider the set
`R_{rnKt}[s]`, which is defined in the natural way using rnKt instead of nKt", i.e.
`R_{rnKt}[s] = {x ∈ {0,1}^* | rnKt(x) ≥ s(|x|)}`.

**Formalization Note.** `s : ℕ → ℝ` as in the base `RnKt`; `rnKt = rnKt_{2/3}`. -/
def RrnKt (U : Machine) (s : ℕ → ℝ) : Set (List Bool) :=
  {x | ((s x.length : ℝ) : EReal) ≤ toEReal (rnKt U ∅ (2 / 3) x [])}

end NKtLB.Supplement
