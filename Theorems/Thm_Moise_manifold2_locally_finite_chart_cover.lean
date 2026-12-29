import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex
import Definitions.Def_Moise_Ch0_Ch1_Extra

namespace Moise

theorem manifold2_locally_finite_chart_cover (M : Type*) [TopologicalSpace M]
    (hM : IsTopologicalManifoldWithBoundary 2 M) :
    ∃ (U C : ℕ → Set M) (V : ℕ → Set (EuclideanSpace ℝ (Fin 2))),
      (∀ i, IsOpen (U i)) ∧
      (∀ i, IsCompact (C i)) ∧
      (∀ i, C i ⊆ U i) ∧
      LocallyFinite U ∧
      (⋃ i, interior (C i)) = Set.univ ∧
      (∀ i, IsOpen (V i)) ∧
      (∀ i, Nonempty (U i ≃ₜ {y ∈ V i | (0 : ℝ) ≤ y 0})) := by sorry

end Moise

