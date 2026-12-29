import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_Ch0_Ch1_Extra

namespace Moise

theorem manifoldBoundary_chart_invariant (n : ℕ) (M : Type*) [TopologicalSpace M]
    (hM : IsTopologicalManifoldWithBoundary n M) {x : M} (hx : x ∈ manifoldBoundary n M)
    (U : Set M) (V : Set (EuclideanSpace ℝ (Fin n)))
    (hU : IsOpen U) (hxU : x ∈ U) (hV : IsOpen V)
    (φ : U ≃ₜ {y ∈ V | ∀ h : 0 < n, 0 ≤ y ⟨0, h⟩}) :
    ∃ h : 0 < n, (φ ⟨x, hxU⟩).1 ⟨0, h⟩ = 0 := by sorry

end Moise

