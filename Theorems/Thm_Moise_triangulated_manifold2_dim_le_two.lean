import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex
import Definitions.Def_Moise_Ch0_Ch1_Extra

namespace Moise

theorem triangulated_manifold2_dim_le_two {n : ℕ} (K : EuclideanComplex n)
    (hK : IsTriangulatedManifold 2 K) :
    ∀ σ ∈ K.simplices, σ.dim ≤ 2 := by sorry

end Moise

