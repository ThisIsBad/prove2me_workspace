import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.TotallyDisconnected

namespace Moise

theorem totally_disconnected_compact_plane_tame
    (X : Set (EuclideanSpace ℝ (Fin 2)))
    (hcomp : IsCompact X) (hdisc : IsTotallyDisconnected X) :
    ∃ h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      ∀ x ∈ X, (h x) 1 = 0 := by sorry

end Moise

