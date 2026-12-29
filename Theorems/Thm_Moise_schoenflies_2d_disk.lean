import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Bornology.Basic

namespace Moise

theorem schoenflies_2d_disk
    (γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
    (hγ : Continuous γ) (hinj : Function.Injective γ)
    (inside : Set (EuclideanSpace ℝ (Fin 2)))
    (hinside_open : IsOpen inside) (hinside_conn : IsConnected inside)
    (hinside_bdd : Bornology.IsBounded inside)
    (hinside_fr : frontier inside = Set.range γ)
    (hinside_sub : inside ⊆ (Set.range γ)ᶜ) :
    ∃ φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ closure inside,
      ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (φ ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ : EuclideanSpace ℝ (Fin 2)) = γ x := by sorry

end Moise

