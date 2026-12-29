import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex
import Definitions.Def_Moise_Ch0_Ch1_Extra

namespace Moise

theorem hauptvermutung_2d {n m : ℕ}
    (K₁ : EuclideanComplex n) (K₂ : EuclideanComplex m)
    (h₁ : IsTriangulatedManifold 2 K₁) (h₂ : IsTriangulatedManifold 2 K₂)
    (hhomeo : Nonempty (K₁.polyhedron ≃ₜ K₂.polyhedron)) :
    IsCombinatoriallyEquivalent K₁ K₂ := by sorry

end Moise

