import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Moise

theorem polygonal_arc_in_open_connected_plane (U : Set (EuclideanSpace ℝ (Fin 2)))
    (hU : IsOpen U) (hconn : IsPreconnected U) {P Q : EuclideanSpace ℝ (Fin 2)}
    (hP : P ∈ U) (hQ : Q ∈ U) (hPQ : P ≠ Q) :
    ∃ β : ℝ → EuclideanSpace ℝ (Fin 2),
      β 0 = P ∧ β 1 = Q ∧ ContinuousOn β (Set.Icc 0 1) ∧ Set.InjOn β (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, β t ∈ U) ∧
      ∃ T : Finset ℝ, ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
        (∀ r ∈ T, r ∉ Set.Ioo u v) →
        ∃ A : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2), ∀ t ∈ Set.Icc u v, β t = A t := by sorry

end Moise

