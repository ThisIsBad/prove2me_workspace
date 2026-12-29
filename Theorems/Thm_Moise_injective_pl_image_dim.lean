import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex

namespace Moise

theorem injective_pl_image_dim {m n : ℕ} (K : EuclideanComplex m) (hK : K.IsFinite)
    (M : EuclideanComplex m) (hM : M.IsSubdivision K)
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hF : ∀ ρ ∈ M.simplices, ∃ A : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x ∈ ρ.carrier, F x = A x)
    (hinj : Set.InjOn F K.polyhedron) :
    ∃ (K₂ : EuclideanComplex n) (f : K.polyhedron ≃ₜ K₂.polyhedron),
      K₂.IsFinite ∧ IsPLHomeomorph K K₂ f ∧ (∀ x : K.polyhedron, (f x).1 = F x.1) ∧
      ∀ τ ∈ K₂.simplices, ∃ ρ ∈ M.simplices, τ.dim = ρ.dim := by sorry

end Moise

