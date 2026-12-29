import Mathlib
import Definitions.Def_NKtLB_IsValidUniversal
import Definitions.Def_NKtLB_Supplement_rnKt
import Definitions.Def_NKtLB_Supplement_IsPolySampler
import Definitions.Def_NKtLB_Supplement_sampProb
import Definitions.Def_NKtLB_toEReal
import Definitions.Def_NKtLB_tupleEnc

namespace NKtLB.Supplement

/-- **Theorem 58 (average-case SoI for rnKt)** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Theorem 58, p.38; the second part of Theorem 1,
p.8): "For every polynomial-time samplable distribution family `{D_n}_{n∈ℕ}` supported over
`{0,1}^n × {0,1}^n`, there exists a constant `c > 0` such that for all large enough `n, k ∈ ℕ`,
`Pr_{(x,y)∼D_n}[ rnKt(x, y) ≥ rnKt(x) + rnKt(y | x) − c · log^3 n − log k ] ≥ 1 − 1/k`."

**Formalization Note.** As Theorem 56, with `rnKt = rnKt_{2/3}` (Definition 20) on all three terms;
`log^3 n = (log₂ n)^3`. -/
theorem theorem_58 (U : Machine) (code : Machine → List Bool) (hU : IsValidUniversal U code) :
    ∀ (A : Machine) (q : ℕ), IsPolySampler A q → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → N ≤ k →
      1 - 1 / (k : ℝ) ≤ sampProb A q n (fun x y =>
        toEReal (rnKt U ∅ (2 / 3) x []) + toEReal (rnKt U ∅ (2 / 3) y x)
            - ((c * Real.logb 2 n ^ 3 + Real.logb 2 k : ℝ) : EReal)
          ≤ toEReal (rnKt U ∅ (2 / 3) (tupleEnc [x, y]) [])) := by sorry

end NKtLB.Supplement

