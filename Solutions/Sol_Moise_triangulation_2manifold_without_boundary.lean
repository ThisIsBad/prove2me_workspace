import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex
import Definitions.Def_Moise_Ch0_Ch1_Extra
import Theorems.Thm_Moise_triangulation_2manifold

open Moise in
theorem solution (M : Type*) [TopologicalSpace M]
    (hM : IsTopologicalManifoldWithBoundary 2 M) (hbdry : manifoldBoundary 2 M = ∅) :
    ∃ K : EuclideanComplex 5, Nonempty (K.polyhedron ≃ₜ M) :=
  Moise.triangulation_2manifold M hM
