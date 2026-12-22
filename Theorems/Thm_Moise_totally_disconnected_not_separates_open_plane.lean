import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.TotallyDisconnected

namespace Moise

theorem totally_disconnected_not_separates_open_plane
    (M U : Set (EuclideanSpace ℝ (Fin 2)))
    (hM_comp : IsCompact M) (hM_disc : IsTotallyDisconnected M)
    (hU_open : IsOpen U) (hU_conn : _root_.IsConnected U) (hMU : M ⊆ U) :
    _root_.IsConnected (U \ M) := by sorry

end Moise

