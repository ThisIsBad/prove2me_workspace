import Mathlib
import Definitions.Def_NKtLB_IsValidUniversal
import Definitions.Def_NKtLB_Supplement_pKtime
import Definitions.Def_NKtLB_Supplement_rnKtime
import Definitions.Def_NKtLB_toEReal
import Definitions.Def_NKtLB_tupleEnc

namespace NKtLB.Supplement

/-- **Theorem 57 (semi-SoI for rnK)** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Theorem 57, p.38): "There exists a polynomial `p` such
that, for all sufficiently large `n, t ∈ ℕ` with `t ≥ 4n`, the following holds. For all
`x, y ∈ {0,1}^n`, `pK^t(x, y) ≥ rnK^{p(t)}(x) + rnK^{p(t)}(y | x) − log p(t) − log^3 p(n)`."

**Formalization Note.** For every valid universal machine `U`. `pK^t = pK^t_{2/3}` (Definition 15),
`rnK^t = rnK^t_{2/3}` (Definition 19), unrelativized; `log^3 p(n) = (log₂ p(n))^3`. Quantifiers as in
Theorem 55. -/
theorem theorem_57 (U : Machine) (code : Machine → List Bool) (hU : IsValidUniversal U code) :
    ∃ p : Polynomial ℕ, ∃ N : ℕ, ∀ n t : ℕ, N ≤ n → 4 * n ≤ t →
      ∀ x y : List Bool, x.length = n → y.length = n →
        toEReal (rnKtime U ∅ (2 / 3) (p.eval t) x []) + toEReal (rnKtime U ∅ (2 / 3) (p.eval t) y x)
            - ((Real.logb 2 ((p.eval t : ℕ) : ℝ) + Real.logb 2 ((p.eval n : ℕ) : ℝ) ^ 3 : ℝ) : EReal)
          ≤ toEReal (pKtime U ∅ (2 / 3) t (tupleEnc [x, y]) []) := by sorry

end NKtLB.Supplement

