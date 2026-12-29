import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex

namespace Moise

theorem subdivision_1complex_points {m : ℕ} (K : EuclideanComplex m) (hK : K.IsFinite)
    (hdim : ∀ σ ∈ K.simplices, σ.dim ≤ 1) (S : Set (EuclideanSpace ℝ (Fin m)))
    (hS : S.Finite) (hSK : S ⊆ K.polyhedron) :
    ∃ K' : EuclideanComplex m, K'.IsFinite ∧ K'.IsSubdivision K ∧
      (∀ σ ∈ K'.simplices, σ.dim ≤ 1) ∧ S ⊆ K'.vertices := by sorry

end Moise

