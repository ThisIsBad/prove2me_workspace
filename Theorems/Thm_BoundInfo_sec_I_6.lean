import Mathlib
import Definitions.Def_BoundInfo_Horodecki

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Sec. I.6 (finite-block certificates), arXiv:2607.25838v2, p. 20: the criterion (I.34) holds
for `α = 18/5` with `(m, r) = (5, 3)`, `c = 1`; for `α = 7/2` with `(6, 4)`, `c = 2`; for
`α = 16/5` with `(119, 10)`, `c = 1`; and fails for the other value of `c` in these three cases.
For `α ≥ 4`, `(5, 2)` at `α = 4` and `(5, 1)` at `α = 9/2` and `α = 5`, with `c = 1`, also satisfy
it. The two-copy filter of Sec. I.4 is the member `(m, r) = (2, 1)`, `c = 1`:
`E₁(L₂) = L`, `E₁(C₁) = L + e`, `E₁(C₂) = L + 2e`. -/
theorem sec_I_6 :
    ParityCriterion (18 / 5) 5 3 1 ∧ ¬ ParityCriterion (18 / 5) 5 3 2 ∧
    ParityCriterion (7 / 2) 6 4 2 ∧ ¬ ParityCriterion (7 / 2) 6 4 1 ∧
    ParityCriterion (16 / 5) 119 10 1 ∧ ¬ ParityCriterion (16 / 5) 119 10 2 ∧
    ParityCriterion 4 5 2 1 ∧ ParityCriterion (9 / 2) 5 1 1 ∧ ParityCriterion 5 5 1 1 ∧
    repeatSet 1 (residueClass 2 0) = twoCopyL ∧
    repeatSet 1 (residueClass 2 1) = twoCopyShift 1 ∧
    repeatSet 1 (residueClass 2 2) = twoCopyShift 2 := by sorry

end BoundInfo

