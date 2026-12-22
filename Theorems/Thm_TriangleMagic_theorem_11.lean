import Mathlib
import Definitions.Def_TriangleMagic_TriangleCriterion
import Definitions.Def_TriangleMagic_RandomState

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Theorem 11** (arXiv:2512.16777v2, p. 16). There are constants `c₁, c₂ > 0` such that for all
`n, k ≥ 1`, a state `ρ ∼ π_{2ⁿ,k}` is detected by the Triangle Criterion with probability at most
`exp(c₁ n² − c₂ k)` (the paper's `e^{O(n² − k)}`). -/
theorem theorem_11 :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      piProb n k {ρ | TriangleDetected ρ} ≤
        ENNReal.ofReal (Real.exp (c₁ * (n : ℝ) ^ 2 - c₂ * (k : ℝ))) := by sorry

end TriangleMagic

