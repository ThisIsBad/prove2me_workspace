import Mathlib
import Definitions.Def_OracleDistill_Entropy

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 5** (Entropy cost of the floor in `r = ⌊αn⌋`; arXiv:2609.31596v1, Lemma 5, p. 31). For
all `0 < x ≤ y ≤ 1/2`, `0 ≤ H(y) − H(x) ≤ (y − x) log₂((1 − x)/x)` (A8). In particular, for
`0 < α ≤ 1/4` and `n ≥ 2/α`, the integer `r = ⌊αn⌋` satisfies
`2^{n(H(2α) − H(2r/n))} ≤ ((1 − α)/α)²` (A9). -/
theorem lemma_5 :
    (∀ x y : ℝ, 0 < x → x ≤ y → y ≤ 1 / 2 →
      0 ≤ H2 y - H2 x ∧ H2 y - H2 x ≤ (y - x) * Real.logb 2 ((1 - x) / x)) ∧
    (∀ α : ℝ, 0 < α → α ≤ 1 / 4 → ∀ n : ℕ, 2 / α ≤ (n : ℝ) →
      (2 : ℝ) ^ ((n : ℝ) * (H2 (2 * α) - H2 (2 * (Nat.floor (α * n) : ℝ) / n))) ≤
        ((1 - α) / α) ^ 2) := by sorry

end OracleDistill

