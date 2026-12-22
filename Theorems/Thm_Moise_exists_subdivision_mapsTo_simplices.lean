import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex

namespace Moise

theorem exists_subdivision_mapsTo_simplices {n m : ℕ}
    (K : EuclideanComplex n) (hK : K.IsFinite)
    (L : EuclideanComplex m) (hL : L.IsFinite)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hF : ∀ σ ∈ K.simplices, ∃ A : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m),
      ∀ x ∈ σ.carrier, F x = A x)
    (hmaps : ∀ x ∈ K.polyhedron, F x ∈ L.polyhedron) :
    ∃ M : EuclideanComplex n, M.IsFinite ∧ M.IsSubdivision K ∧
      ∀ ρ ∈ M.simplices, ∃ τ ∈ L.simplices, ∀ x ∈ ρ.carrier, F x ∈ τ.carrier := by sorry

end Moise

