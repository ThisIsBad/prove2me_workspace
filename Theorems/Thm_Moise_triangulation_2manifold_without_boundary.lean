import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex
import Definitions.Def_Moise_Ch0_Ch1_Extra

namespace Moise

theorem triangulation_2manifold_without_boundary (M : Type*) [TopologicalSpace M]
    (hM : IsTopologicalManifoldWithBoundary 2 M) (hbdry : manifoldBoundary 2 M = ∅) :
    ∃ K : EuclideanComplex 5, Nonempty (K.polyhedron ≃ₜ M) := by sorry

end Moise

