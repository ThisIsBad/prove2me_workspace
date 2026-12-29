import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex
import Definitions.Def_Moise_Ch0_Ch1_Extra

namespace Moise

theorem combEquiv_of_plHomeomorph {n m : ℕ}
    (K₁ : EuclideanComplex n) (K₂ : EuclideanComplex m)
    (f : K₁.polyhedron ≃ₜ K₂.polyhedron) (hf : IsPLHomeomorph K₁ K₂ f) :
    IsCombinatoriallyEquivalent K₁ K₂ := by sorry

end Moise

