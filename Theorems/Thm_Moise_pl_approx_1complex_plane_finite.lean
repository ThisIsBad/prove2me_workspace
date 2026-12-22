import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex

namespace Moise

theorem pl_approx_1complex_plane_finite {m : ℕ}
    (K₁ : EuclideanComplex m) (hfin : K₁.IsFinite) (hdim : ∀ σ ∈ K₁.simplices, σ.dim ≤ 1)
    (h : K₁.polyhedron → EuclideanSpace ℝ (Fin 2)) (hh : Topology.IsEmbedding h)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K₂ : EuclideanComplex 2) (f : K₁.polyhedron ≃ₜ K₂.polyhedron),
      IsPLHomeomorph K₁ K₂ f ∧
      (∀ x : K₁.polyhedron, dist (f x).1 (h x) < ε) ∧
      (∀ v ∈ K₁.vertices, ∀ hv : v ∈ K₁.polyhedron, (f ⟨v, hv⟩).1 = h ⟨v, hv⟩) := by sorry

end Moise

