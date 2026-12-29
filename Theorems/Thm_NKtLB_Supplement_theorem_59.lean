import Mathlib
import Definitions.Def_NKtLB_IsValidUniversal
import Definitions.Def_NKtLB_Supplement_SoIAt
import Definitions.Def_NKtLB_Supplement_pnKt
import Definitions.Def_NKtLB_Supplement_UNSAT
import Definitions.Def_NKtLB_Supplement_AMTIME
import Definitions.Def_NKtLB_Supplement_twoPolylog

namespace NKtLB.Supplement

/-- **Theorem 59 (worst-case SoI for pnKt implies `UNSAT ∉ AMTIME[2^{log^d n}]`)** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026),
Theorem 59, p.39): "Item 1 implies Item 2 in the following.
1. (Worst-Case Symmetry of Information for pnKt). There exists a constant `c > 0` such that for
all large enough `n ∈ ℕ` and `x, y ∈ {0,1}^n`, `pnKt(x, y) ≥ pnKt(x) + pnKt(y | x) − log^c n`.
2. `UNSAT ∉ AMTIME[2^{log^d n}]` for any `d ≥ 1`."

**Formalization Note.** For every valid universal machine `U`. `pnKt = pnKt_{2/3}` (Definition 22),
unrelativized; `log^c n = (log₂ n)^c`; `d` ranges over the reals `d ≥ 1`; `UNSAT` is over CNF formulas
(`CNF.enc`); `AMTIME[T]` is time `O(T)`. -/
theorem theorem_59 (U : Machine) (code : Machine → List Bool) (hU : IsValidUniversal U code) :
    (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → SoIAt (fun x y => pnKt U ∅ (2 / 3) x y) n (Real.logb 2 n ^ c)) →
      ∀ d : ℝ, 1 ≤ d → UNSAT ∉ AMTIME (twoPolylog d) := by sorry

end NKtLB.Supplement

