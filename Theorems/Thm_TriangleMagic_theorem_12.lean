import Mathlib
import Definitions.Def_TriangleMagic_Witness
import Definitions.Def_TriangleMagic_RandomState

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Theorem 12** (arXiv:2512.16777v2, p. 17). Assume the minimal purity of `n`-qubit magic states is
`1/(d − 1/2)` (`d = 2ⁿ`). For `ρ ∼ π_{d,k}`: (E13) every magic witness detects magic with
probability at most `2 exp(−(√(1 + 1/√2) − 1)² k)`; (E14) every linear detection method with `M`
observables detects magic with probability at most
`2 exp(M ln(4√M d) − (√(1/2 + 1/√2) − 1)² k)`. -/
theorem theorem_12 (n : ℕ) (hn : 1 ≤ n) (hr : minMagicPurity n = 1 / ((2 : ℝ) ^ n - 1 / 2))
    (k : ℕ) (hk : 1 ≤ k) :
    (∀ W : Mat n, IsMagicWitness W →
      piProb n k {ρ | ovl W ρ < 0} ≤
        ENNReal.ofReal (2 * Real.exp (-(Real.sqrt (1 + 1 / Real.sqrt 2) - 1) ^ 2 * (k : ℝ)))) ∧
    (∀ M : ℕ, 1 ≤ M → ∀ O : Fin M → Mat n, (∀ i, (O i).IsHermitian) →
      piProb n k {ρ | LinearDetects O ρ} ≤
        ENNReal.ofReal (2 * Real.exp ((M : ℝ) * Real.log (4 * Real.sqrt M * (2 : ℝ) ^ n) -
          (Real.sqrt (1 / 2 + 1 / Real.sqrt 2) - 1) ^ 2 * (k : ℝ)))) := by sorry

end TriangleMagic

