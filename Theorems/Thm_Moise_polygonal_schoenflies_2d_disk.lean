import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.Connected.Basic
import Definitions.Def_Moise_EuclideanComplex

namespace Moise

theorem polygonal_schoenflies_2d_disk (P : EuclideanComplex 2)
    (hfin : P.IsFinite) (hdim : ∀ σ ∈ P.simplices, σ.dim ≤ 1)
    (hS1 : Nonempty (P.polyhedron ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (inside : Set (EuclideanSpace ℝ (Fin 2)))
    (hinside_open : IsOpen inside) (hinside_conn : IsConnected inside)
    (hinside_bdd : Bornology.IsBounded inside)
    (hinside_fr : frontier inside = P.polyhedron)
    (hinside_sub : inside ⊆ P.polyhedronᶜ) :
    ∃ (K_in K_Δ : EuclideanComplex 2),
      K_in.polyhedron = closure inside ∧
      K_Δ.polyhedron = convexHull ℝ
        ({(0 : EuclideanSpace ℝ (Fin 2)),
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0],
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∃ f : K_in.polyhedron ≃ₜ K_Δ.polyhedron,
        IsPLHomeomorph K_in K_Δ f ∧
        Subtype.val '' (f '' (Subtype.val ⁻¹' P.polyhedron)) =
          frontier (convexHull ℝ
            ({(0 : EuclideanSpace ℝ (Fin 2)),
              (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0],
              (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]} : Set (EuclideanSpace ℝ (Fin 2)))) := by sorry

end Moise

