import Definitions.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem lem22 {p ε b α x : ℝ} (hp : 2 < p) (hε0 : 0 < ε) (hε1 : ε < 1) (hb : bZero p ε < b)
    (hα : IsAlphaRoot p b α) (hx1 : 1 ≤ x) (hxb : x ≤ b) :
    -(conjExp p * x ^ (1 + 1 / conjExp p) *
        deriv (fun y => fStar p α y ^ (p / conjExp p)) x) / (1 + (p * conjExp p + ε) * α ^ 2) ≤
      Real.sin (α * Real.log x) ^ (p / conjExp p) := by
  sorry

end Gadjev2026Hardy

