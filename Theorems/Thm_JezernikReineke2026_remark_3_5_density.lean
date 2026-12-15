import Definitions.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem remark_3_5_density (k : ℕ) (hk : 2 ≤ k) :
    Filter.Tendsto (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun d : ℕ =>
          Int.fract (epsOpt k * d) < 1 / Real.sqrt d)).card : ℝ) / N)
      Filter.atTop (nhds 0) := by
  sorry

end JezernikReineke2026

