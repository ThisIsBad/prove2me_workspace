import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex
import Definitions.Def_Moise_Ch0_Ch1_Extra

namespace Moise

theorem pl_approx_homeomorph_open_plane
    (U V : Set (EuclideanSpace ℝ (Fin 2))) (hU : IsOpen U) (hV : IsOpen V)
    (h : U ≃ₜ V) (C : Set (EuclideanSpace ℝ (Fin 2)))
    (hC_compact : IsCompact C) (hCU : C ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K₁ K₂ : EuclideanComplex 2) (hK₁U : K₁.polyhedron ⊆ U),
      K₁.IsFinite ∧ K₂.IsFinite ∧ C ⊆ K₁.polyhedron ∧ K₂.polyhedron ⊆ V ∧
      ∃ f : K₁.polyhedron ≃ₜ K₂.polyhedron,
        IsPLHomeomorph K₁ K₂ f ∧
        ∀ x : K₁.polyhedron, x.1 ∈ C →
          dist (f x).1 (h ⟨x.1, hK₁U x.2⟩).1 < ε := by sorry

end Moise

