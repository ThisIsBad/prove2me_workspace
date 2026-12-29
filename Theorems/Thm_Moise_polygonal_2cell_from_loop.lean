import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex

namespace Moise

theorem polygonal_2cell_from_loop {n : ℕ}
    (σ : Simplex n) (hσ_dim : σ.dim = 2)
    (Kσ : EuclideanComplex n) (hKσ : Kσ.simplices = {τ : Simplex n | τ.IsFace σ})
    (P : EuclideanComplex 2) (hP_fin : P.IsFinite)
    (hP_dim : ∀ τ ∈ P.simplices, τ.dim ≤ 1)
    (g_bd : (Kσ.skeleton 1).polyhedron ≃ₜ P.polyhedron)
    (hg_bd : IsPLHomeomorph (Kσ.skeleton 1) P g_bd) :
    ∃ (C_P : EuclideanComplex 2),
      C_P.IsFinite ∧
      C_P.polyhedron ⊆ convexHull ℝ P.polyhedron ∧
      P.polyhedron ⊆ C_P.polyhedron ∧
      IsOpen (C_P.polyhedron \ P.polyhedron) ∧
      ∃ (ψ : Kσ.polyhedron ≃ₜ C_P.polyhedron),
        IsPLHomeomorph Kσ C_P ψ ∧
        ∀ (x : (Kσ.skeleton 1).polyhedron) (hx : x.1 ∈ Kσ.polyhedron),
          (ψ ⟨x.1, hx⟩).1 = (g_bd x).1 := by sorry

end Moise

