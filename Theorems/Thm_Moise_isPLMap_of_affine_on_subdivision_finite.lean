import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex

namespace Moise

theorem isPLMap_of_affine_on_subdivision_finite {n m : ℕ}
    (K₁ : EuclideanComplex n) (K₂ : EuclideanComplex m)
    (h₁ : K₁.IsFinite) (h₂ : K₂.IsFinite)
    (h : K₁.polyhedron → K₂.polyhedron) (hc : Continuous h)
    (L : EuclideanComplex n) (hL : L.IsSubdivision K₁)
    (haff : ∀ ρ ∈ L.simplices, ∃ A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m),
      ∀ x : K₁.polyhedron, x.1 ∈ ρ.carrier → (h x : EuclideanSpace ℝ (Fin m)) = A x.1) :
    IsPLMap K₁ K₂ h := by sorry

end Moise

