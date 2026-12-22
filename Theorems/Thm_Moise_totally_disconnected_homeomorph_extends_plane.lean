import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.TotallyDisconnected

namespace Moise

theorem totally_disconnected_homeomorph_extends_plane
    (M M' : Set (EuclideanSpace ℝ (Fin 2)))
    (hM_comp : IsCompact M) (hM'_comp : IsCompact M')
    (hM_disc : IsTotallyDisconnected M) (hM'_disc : IsTotallyDisconnected M')
    (f : M ≃ₜ M') :
    ∃ F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      ∀ x : M, F x.1 = (f x).1 := by sorry

end Moise

