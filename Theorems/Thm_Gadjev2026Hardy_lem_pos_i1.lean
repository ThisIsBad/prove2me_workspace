import Definitions.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem lem_pos_i1 {p : ℝ} (hp : 2 < p) {n : ℕ} (hn : 2 ≤ n) :
    3 / 32 < (Real.log 2 ^ 2 + 2 * conjExp p ^ 2) / (2 : ℝ) ^ (1 / conjExp p) +
      2 / 3 * (conjExp p / (2 : ℝ) ^ (3 / conjExp p)) - Real.log 2 ^ 2 -
      2 * conjExp p * ∑ k ∈ Icc 2 n, 1 / (k : ℝ) ^ (1 + 2 / conjExp p) -
      (Real.log 2 ^ 2 - conjExp p * Real.log 2 + 3 / 2 * conjExp p ^ 2) /
        (conjExp p * (2 : ℝ) ^ (1 + 2 / conjExp p)) := by
  sorry

end Gadjev2026Hardy

