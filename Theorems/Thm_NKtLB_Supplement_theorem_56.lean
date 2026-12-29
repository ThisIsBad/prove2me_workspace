import Mathlib
import Definitions.Def_NKtLB_IsValidUniversal
import Definitions.Def_NKtLB_Supplement_pKt
import Definitions.Def_NKtLB_Supplement_pnKt
import Definitions.Def_NKtLB_Supplement_IsPolySampler
import Definitions.Def_NKtLB_Supplement_sampProb
import Definitions.Def_NKtLB_toEReal
import Definitions.Def_NKtLB_tupleEnc

namespace NKtLB.Supplement

/-- **Theorem 56 (average-case SoI for pnKt)** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Theorem 56, p.37; the stronger form of the first
part of Theorem 1, p.8): "For every polynomial-time samplable distribution family `{D_n}_{n∈ℕ}`
supported over `{0,1}^n × {0,1}^n`, there exists a constant `c > 0` such that for all large enough
`n, k ∈ ℕ`, `Pr_{(x,y)∼D_n}[ pnKt(x, y) ≥ pKt(x) + pnKt(y | x) − c · log n − log k ] ≥ 1 − 1/k`."

**Formalization Note.** For every valid universal machine `U`. A samplable family is a sampler
`(A, q)` with `IsPolySampler A q` (time and randomness `n^q + q`), and `Pr_{D_n}` is `sampProb A q n`.
`pKt = pKt_{2/3}`, `pnKt = pnKt_{2/3}` (Definitions 16, 22), unrelativized. "For all large enough
`n, k`" is `∃ N, ∀ n ≥ N, ∀ k ≥ N`; `c` depends on the family only. `log = log₂`. -/
theorem theorem_56 (U : Machine) (code : Machine → List Bool) (hU : IsValidUniversal U code) :
    ∀ (A : Machine) (q : ℕ), IsPolySampler A q → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → N ≤ k →
      1 - 1 / (k : ℝ) ≤ sampProb A q n (fun x y =>
        toEReal (pKt U ∅ (2 / 3) x []) + toEReal (pnKt U ∅ (2 / 3) y x)
            - ((c * Real.logb 2 n + Real.logb 2 k : ℝ) : EReal)
          ≤ toEReal (pnKt U ∅ (2 / 3) (tupleEnc [x, y]) [])) := by sorry

end NKtLB.Supplement

