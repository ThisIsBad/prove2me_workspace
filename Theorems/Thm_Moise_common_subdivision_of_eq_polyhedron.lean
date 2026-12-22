import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex

namespace Moise

theorem common_subdivision_of_eq_polyhedron {n : ℕ}
    (K₁ K₂ : EuclideanComplex n) (h₁ : K₁.IsFinite) (h₂ : K₂.IsFinite)
    (heq : K₁.polyhedron = K₂.polyhedron) :
    ∃ K : EuclideanComplex n, K.IsFinite ∧ K.IsSubdivision K₁ ∧ K.IsSubdivision K₂ := by sorry

end Moise

