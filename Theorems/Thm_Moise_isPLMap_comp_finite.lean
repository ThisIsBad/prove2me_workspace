import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex

namespace Moise

theorem isPLMap_comp_finite {n m k : ℕ}
    (K₁ : EuclideanComplex n) (K₂ : EuclideanComplex m) (K₃ : EuclideanComplex k)
    (h₁ : K₁.IsFinite) (h₂ : K₂.IsFinite) (h₃ : K₃.IsFinite)
    (f : K₁.polyhedron → K₂.polyhedron) (g : K₂.polyhedron → K₃.polyhedron)
    (hf : IsPLMap K₁ K₂ f) (hg : IsPLMap K₂ K₃ g) :
    IsPLMap K₁ K₃ (g ∘ f) := by sorry

end Moise

