import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex
import Definitions.Def_Moise_Ch0_Ch1_Extra
import Definitions.Def_Moise_Surfaces

namespace Moise

theorem eulerChar_cell2_eq_one {n : ℕ} (K : EuclideanComplex n)
    (hfin : K.IsFinite) (hcell : IsCell 2 K.polyhedron) :
    eulerChar K = 1 := by sorry

end Moise

