import Mathlib
import Definitions.Def_NKtLB_nKt
import Definitions.Def_NKtLB_toEReal

namespace NKtLB

/-- **`R_{nKt}[s]`** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), §1.2.4, p.12): "for `s: ℕ → ℕ`, we let
`R_{nKt[s]} = {x ∈ {0,1}^* | nKt(x) ≥ s(|x|)}`."

**Formalization Note.** `s : ℕ → ℝ`, so that `R_{nKt[γ·n]}` (Theorem 8) is `RnKt U (fun n => γ * n)`
without rounding; for integer-valued `s` it is the paper's set. -/
def RnKt (U : Machine) (s : ℕ → ℝ) : Set (List Bool) :=
  {x | ((s x.length : ℝ) : EReal) ≤ toEReal (nKt U ∅ ⊤ x [] [])}

end NKtLB
