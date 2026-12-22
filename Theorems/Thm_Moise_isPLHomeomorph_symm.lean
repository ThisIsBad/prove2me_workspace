import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex

namespace Moise

theorem isPLHomeomorph_symm {n m : ℕ}
    (K₁ : EuclideanComplex n) (K₂ : EuclideanComplex m)
    (f : K₁.polyhedron ≃ₜ K₂.polyhedron)
    (hf : IsPLHomeomorph K₁ K₂ f) :
    IsPLHomeomorph K₂ K₁ f.symm := by sorry

end Moise

