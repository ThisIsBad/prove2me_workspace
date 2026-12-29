import Mathlib
import Definitions.Def_NKtLB_IsValidUniversal
import Definitions.Def_NKtLB_Supplement_pKtime
import Definitions.Def_NKtLB_Supplement_pnKtime
import Definitions.Def_NKtLB_toEReal
import Definitions.Def_NKtLB_tupleEnc

namespace NKtLB.Supplement

/-- **Theorem 55 (semi-SoI for pnK)** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Theorem 55, p.36): "There exists a polynomial `p` such
that, for all sufficiently large `n, t ∈ ℕ` with `t ≥ 4n`, the following holds. For all
`x, y ∈ {0,1}^n`, `pK^t(x, y) ≥ pK^{p(t)}(x) + pnK^{p(t)}(y | x) − log p(t)`."

**Formalization Note.** For every valid universal machine `U`. `pK^t = pK^t_{2/3}` (Definition 15),
`pnK^t = pnK^t_{2/3}` (Definition 21), unrelativized; `(x, y)` is `tupleEnc [x, y]`. A polynomial is a
`Polynomial ℕ`; "sufficiently large `n, t` with `t ≥ 4n`" is `∃ N, ∀ n ≥ N, ∀ t ≥ 4n` (`t ≥ 4n ≥ N`).
`log = log₂`. -/
theorem theorem_55 (U : Machine) (code : Machine → List Bool) (hU : IsValidUniversal U code) :
    ∃ p : Polynomial ℕ, ∃ N : ℕ, ∀ n t : ℕ, N ≤ n → 4 * n ≤ t →
      ∀ x y : List Bool, x.length = n → y.length = n →
        toEReal (pKtime U ∅ (2 / 3) (p.eval t) x []) + toEReal (pnKtime U ∅ (2 / 3) (p.eval t) y x)
            - ((Real.logb 2 ((p.eval t : ℕ) : ℝ) : ℝ) : EReal)
          ≤ toEReal (pKtime U ∅ (2 / 3) t (tupleEnc [x, y]) []) := by sorry

end NKtLB.Supplement

