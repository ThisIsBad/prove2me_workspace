import Definitions.Def_Yao2026CycleCounts_Defs
import Mathlib

namespace Yao2026CycleCounts

open Finset Filter Topology

theorem prop25_asymp {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα : α < 2 / 3) :
    Tendsto (fun k : ℕ => gammaK c α k / (lam c α ^ k / (2 * k))) atTop (𝓝 1) := by
  sorry

end Yao2026CycleCounts

