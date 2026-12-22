import Mathlib
import Definitions.Def_TriangleMagic_Witness
import Definitions.Def_TriangleMagic_RandomState

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Theorem 8** (arXiv:2512.16777v2, p. 5). If Conjecture 1 holds, then there is a constant
`c₁ > 0` such that every magic witness detects the magic of `ρ ∼ π_{d,k}` with probability at most
`exp(−c₁ k)`; and there is a constant `c₂ > 0` such that magic is detected from the expectation
values of `M` observables with probability at most `exp(M ln(4√M d) − c₂ k)`. Conjecture 1 is
assumed at the qubit number in question. -/
theorem theorem_8 :
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → Conjecture1 n →
      ∀ W : Mat n, IsMagicWitness W →
        piProb n k {ρ | ovl W ρ < 0} ≤ ENNReal.ofReal (Real.exp (-c₁ * (k : ℝ)))) ∧
    (∃ c₂ : ℝ, 0 < c₂ ∧ ∀ n k M : ℕ, 1 ≤ n → 1 ≤ k → 1 ≤ M → Conjecture1 n →
      ∀ O : Fin M → Mat n, (∀ i, (O i).IsHermitian) →
        piProb n k {ρ | LinearDetects O ρ} ≤
          ENNReal.ofReal (Real.exp ((M : ℝ) * Real.log (4 * Real.sqrt M * (2 : ℝ) ^ n) -
            c₂ * (k : ℝ)))) := by sorry

end TriangleMagic

