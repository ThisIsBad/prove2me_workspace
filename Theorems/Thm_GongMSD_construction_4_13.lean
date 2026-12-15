import Mathlib
import Definitions.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Construction 4.13** (`2^s C^{s-1}Z → 2 C^{s-1}Z` at distance `2`; arXiv:2608.09727v1, p. 31).
For every `s ≥ 2`, the Reed-Solomon rows `ev(x²), ev(x)` (logical) and `ev(1)` over all points of
`F_{2^s}` form an X-generator matrix satisfying Eq. (63) with `k = 2` and Z-distance `2`. -/
theorem construction_4_13 (s : ℕ) (hs : 2 ≤ s) :
    IsXGenerator (mat413 (F := BinField s)) 2 ∧ TwistedSOrth s (mat413 (F := BinField s)) 2 ∧
      zDistance (mat413 (F := BinField s)) 2 = 2 := by sorry

end GongMSD

