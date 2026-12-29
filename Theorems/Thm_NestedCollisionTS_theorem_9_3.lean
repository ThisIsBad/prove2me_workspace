import Mathlib
import Definitions.Def_NestedCollisionTS_Basic
import Definitions.Def_NestedCollisionTS_Models
import Definitions.Def_NestedCollisionTS_Compressed
import Definitions.Def_NestedCollisionTS_Advice
import Definitions.Def_NestedCollisionTS_Capacity

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Theorem 9.3** (arXiv:2602.23763v3, p. 54). Let `H : [M] → [N]`, `G : [M]^ℓ → [N₀]` be two
random oracles. For any `{y_H}` and any uniform quantum algorithm `𝒜` with space `S`, `T` queries
to `H` and `T` `HaO` queries to `G`, the sum-`{y_H}` `ℓ`-tuple capacity `K_{y_H}(𝒜)` is upper
bounded by `Õ(S^{2ℓ+2} T² N^{-2/(ℓ+1)})` if `S = Ω(log N)` and `S = O(N^{1/((ℓ+1)(2ℓ+1))})`.

Reading: `N = 2^n`, `N₀ = 2^{n₀}`; `Õ` hides only the factor `n₀ = log N₀` (proof, p. 63); `ℓ ≥ 1`
and `c_M, c_lo, c_hi > 0` fixed first (`M ≤ N^{c_M}`, `M = poly(N)` as used on p. 63); `C > 0` and
`N_*` depend only on them. -/
theorem theorem_9_3 (l : ℕ) (hl : 1 ≤ l) (cM clo chi : ℝ) (hcM : 0 < cM) (hclo : 0 < clo)
    (hchi : 0 < chi) :
    ∃ C : ℝ, 0 < C ∧ ∃ Nstar : ℕ, ∀ n n0 M : ℕ, Nstar ≤ 2 ^ n → (M : ℝ) ≤ ((2 : ℝ) ^ n) ^ cM →
      ∀ S T : ℕ, clo * Real.log ((2 : ℝ) ^ n) ≤ S →
        (S : ℝ) ≤ chi * ((2 : ℝ) ^ n) ^ ((1 : ℝ) / (((l : ℝ) + 1) * (2 * l + 1))) →
      ∀ (yH : (Fin M → Fin (2 ^ n)) → Fin (2 ^ n)) (A : USpaceAlg M l n n0),
        Fintype.card A.Q ≤ 2 ^ S → numH A.prog ≤ T → numG A.prog ≤ T →
        capacity yH A.q0 A.prog ≤
          C * n0 * (S : ℝ) ^ (2 * l + 2) * (T : ℝ) ^ 2 *
            ((2 : ℝ) ^ n) ^ (-(2 : ℝ) / ((l : ℝ) + 1)) := by sorry

end NestedCollisionTS

