import Mathlib
import Definitions.Def_NKtLB_IsValidUniversal
import Definitions.Def_NKtLB_Supplement_rKt
import Definitions.Def_NKtLB_Supplement_pKt
import Definitions.Def_NKtLB_nKt
import Definitions.Def_NKtLB_Supplement_rnKt
import Definitions.Def_NKtLB_Supplement_pnKt
import Definitions.Def_NKtLB_toEReal
import Definitions.Def_NKtLB_tupleEnc

namespace NKtLB.Supplement

/-- **Theorem 66 (= Theorem 3, Strong Failure of SoI in Some Oracle World)** (Goldberg, Hu, Lu, Lyu, Oliveira, *Asymmetry and Complexity of Nondeterministic Computations*, arXiv:2610.20188 (version of October 13, 2026), Theorem 66, p.43,
restating Theorem 3, p.9): "There exist an oracle `O` and a constant `ε > 0` such that, for every
complexity measure `μ ∈ {rKt, pKt, nKt, rnKt, pnKt}`, the following holds. For all sufficiently large
`n ∈ ℕ`, there exist strings `x, y ∈ {0,1}^n` such that `μ^O(x, y) < μ^O(x) + μ^O(y | x) − ε · n`."

**Formalization Note.** For every valid universal machine `U`; `O` and `ε` are chosen before `μ`
(the threshold may depend on `μ`). The relativized measures give the oracle `O` to `U` (p.22): `rKt`,
`pKt`, `rnKt`, `pnKt` with `λ = 2/3` and the base `nKt` without query bound. -/
theorem theorem_66 (U : Machine) (code : Machine → List Bool) (hU : IsValidUniversal U code) :
    ∃ O : Set (List Bool), ∃ ε : ℝ, 0 < ε ∧
      ∀ mu ∈ ({fun x y => rKt U O (2 / 3) x y, fun x y => pKt U O (2 / 3) x y,
          fun x y => nKt U O ⊤ x y [], fun x y => rnKt U O (2 / 3) x y,
          fun x y => pnKt U O (2 / 3) x y} : Set (List Bool → List Bool → ℕ∞)),
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ x y : List Bool, x.length = n ∧ y.length = n ∧
          toEReal (mu (tupleEnc [x, y]) []) <
            toEReal (mu x []) + toEReal (mu y x) - ((ε * n : ℝ) : EReal) := by sorry

end NKtLB.Supplement

