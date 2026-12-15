import Mathlib
import Definitions.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Construction 4.14** (`(2^s + 1) C^{s-1}Z → 1 C^{s-1}Z` at distance `3`; arXiv:2608.09727v1,
p. 31). For every `s ≥ 2`, the projective padding `(0 | ev(x²))` (logical), `(1 | ev(x))`,
`(0 | ev(1))` is an X-generator matrix satisfying Eq. (63) with `k = 1` and Z-distance `3`. -/
theorem construction_4_14 (s : ℕ) (hs : 2 ≤ s) :
    IsXGenerator (mat414 (F := BinField s)) 1 ∧ TwistedSOrth s (mat414 (F := BinField s)) 1 ∧
      zDistance (mat414 (F := BinField s)) 1 = 3 := by sorry

end GongMSD

