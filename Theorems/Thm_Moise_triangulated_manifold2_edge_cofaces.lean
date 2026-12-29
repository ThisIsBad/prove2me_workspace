import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex
import Definitions.Def_Moise_Ch0_Ch1_Extra

namespace Moise

theorem triangulated_manifold2_edge_cofaces {n : ℕ} (K : EuclideanComplex n)
    (hK : IsTriangulatedManifold 2 K)
    {e : Simplex n} (he : e ∈ K.simplices) (he_dim : e.dim = 1) :
    let S := {τ ∈ K.simplices | e.IsFace τ ∧ τ.dim = 2}
    S.Nonempty ∧ S.ncard ≤ 2 := by sorry

end Moise

