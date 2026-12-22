import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex

namespace Moise

theorem plHomeomorph_simplex2_boundary_extends {m₁ m₂ : ℕ}
    (K₁ : EuclideanComplex m₁) (σ₁ : Simplex m₁) (hσ₁ : σ₁.dim = 2)
    (hK₁ : K₁.simplices = {τ : Simplex m₁ | τ.IsFace σ₁})
    (K₂ : EuclideanComplex m₂) (σ₂ : Simplex m₂) (hσ₂ : σ₂.dim = 2)
    (hK₂ : K₂.simplices = {τ : Simplex m₂ | τ.IsFace σ₂})
    (f : (K₁.skeleton 1).polyhedron ≃ₜ (K₂.skeleton 1).polyhedron)
    (hf : IsPLHomeomorph (K₁.skeleton 1) (K₂.skeleton 1) f) :
    ∃ F : K₁.polyhedron ≃ₜ K₂.polyhedron,
      IsPLHomeomorph K₁ K₂ F ∧
      ∀ (x : (K₁.skeleton 1).polyhedron) (hx : x.1 ∈ K₁.polyhedron),
        (F ⟨x.1, hx⟩).1 = (f x).1 := by sorry

end Moise

