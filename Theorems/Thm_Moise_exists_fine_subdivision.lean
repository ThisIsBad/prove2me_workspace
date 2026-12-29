import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex
import Definitions.Def_Moise_Ch0_Ch1_Extra
import Definitions.Def_Moise_Triangulation3D

namespace Moise

theorem exists_fine_subdivision {n : ℕ}
    (K : EuclideanComplex n) (hdim : ∀ σ ∈ K.simplices, σ.dim ≤ 2)
    (δ : Simplex n → ℝ) (hδ : ∀ τ ∈ K.simplices, 0 < δ τ) :
    ∃ L : EuclideanComplex n, L.IsSubdivision K ∧
      ∀ σ ∈ L.simplices, ∀ τ ∈ K.simplices, σ.carrier ⊆ τ.carrier →
        ∀ x ∈ σ.carrier, ∀ y ∈ σ.carrier, dist x y < δ τ := by sorry

end Moise

