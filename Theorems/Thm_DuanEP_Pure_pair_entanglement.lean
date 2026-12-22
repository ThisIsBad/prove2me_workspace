import Mathlib
import Definitions.Def_DuanEP_Pure_pairCoeff
import Definitions.Def_DuanEP_Pure_entanglement

open scoped ENNReal

namespace DuanEP.Pure

/-- The two-mode squeezed state (1) is normalized and its entanglement is
`E(|Ψ⟩_{AᵢBᵢ}) = cosh²(r) log(cosh²(r)) − sinh²(r) log(sinh²(r))`
(Duan, Giedke, Cirac, Zoller, *Entanglement purification of Gaussian continuous variable quantum states*, arXiv:quant-ph/9912017v2, unnumbered, p. 1, after Eq. (1)).

**Formalization Note** Every real `r` (the paper has `r ≥ 0`; the formula is even in `r`).
Logarithms are natural. At `r = 0` the term `sinh²(0) log(sinh²(0))` is `0 · log 0 = 0`, as in the
convention `0 log 0 = 0`, and Lean's `Real.log 0 = 0` agrees. The right side is nonnegative, so
`ENNReal.ofReal` loses nothing. -/
theorem pair_entanglement (r : ℝ) :
    HasSum (fun p : ℕ × ℕ => ‖pairCoeff r p‖ ^ 2) 1 ∧
      entanglement (pairCoeff r) = ENNReal.ofReal
        (Real.cosh r ^ 2 * Real.log (Real.cosh r ^ 2) - Real.sinh r ^ 2 * Real.log (Real.sinh r ^ 2)) := by sorry

end DuanEP.Pure

