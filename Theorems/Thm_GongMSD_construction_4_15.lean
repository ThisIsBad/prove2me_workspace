import Mathlib
import Definitions.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Construction 4.15** (`4CS → 1CS` at `d = 2`; arXiv:2608.09727v1, pp. 32-33). For every
`ω ∈ F_4` with `ω² = ω + 1`, the matrix (68) is an X-generator matrix satisfying Eq. (67) with
`k = 1` and Z-distance `2`; and on the gadgetized binary code (69) (right), transversal `T` with metric
`Γ = (1,1,-1)^{×4}` has exponent `2 x₁y₁` (logical `CS`) up to a diagonal-Clifford exponent mod 8. -/
theorem construction_4_15 (ω : BinField 2) (hω : ω ^ 2 = ω + 1) :
    IsXGenerator (mat415 ω) 1 ∧ ThreeOrth (mat415 ω) 1 ∧ zDistance (mat415 ω) 1 = 2 ∧
      ImplementsUpToClifford 8
        (tExponent (fun i : Fin 12 => if i.val % 3 = 2 then -1 else 1)
          ![![0,0,0, 1,0,1, 0,1,1, 1,1,0], ![0,0,0, 0,1,1, 1,1,0, 1,0,1],
            ![1,0,1, 1,0,1, 1,0,1, 1,0,1], ![0,1,1, 0,1,1, 0,1,1, 0,1,1]])
        (fun z => 2 * liftBit 8 (z 0) * liftBit 8 (z 1)) := by sorry

end GongMSD

