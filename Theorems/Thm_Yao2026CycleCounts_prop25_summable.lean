import Definitions.Def_Yao2026CycleCounts_Defs
import Mathlib

namespace Yao2026CycleCounts

open Finset Filter Topology

theorem prop25_summable {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα : α < 2 / 3) :
    Summable (fun k : ℕ => gammaK c α (k + 3)) ↔ lam c α < 1 := by
  sorry

end Yao2026CycleCounts

