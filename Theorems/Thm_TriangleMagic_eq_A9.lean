import Mathlib
import Definitions.Def_TriangleMagic_TriangleCriterion

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Appendix A 2, Eq. (A9)** (arXiv:2512.16777v2, p. 10). The number of nearest-neighbour
stabilizer sets `{ψᵢ, ψⱼ, ψₖ}` of `n` qubits is
`(4/3)(2ⁿ − 1) · #{stabilizer states} = (4/3)(2ⁿ − 1) 2ⁿ ∏_{i=1}^{n} (2ⁱ + 1)` (stated multiplied
by `3`), and this number is `2^{O(n²)}`. -/
theorem eq_A9 :
    (∀ n : ℕ, 1 ≤ n →
      3 * (nnTriples n).ncard = 4 * (2 ^ n - 1) * 2 ^ n * ∏ i ∈ Finset.Icc 1 n, (2 ^ i + 1)) ∧
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → (nnTriples n).ncard ≤ 2 ^ (C * n ^ 2) := by sorry

end TriangleMagic

