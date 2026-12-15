import Definitions.Def_Gadjev2026Hardy_Defs
import Mathlib

namespace Gadjev2026Hardy

open Finset Real Filter

theorem lem_pos_i2 {p : ℝ} (hp : 2 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ i : ℕ, 2 ≤ i →
      c < 2 * conjExp p ^ 2 - 3 / 4 + 2 * conjExp p / (3 * (i : ℝ) ^ (2 / conjExp p)) -
        2 * conjExp p / (i : ℝ) ^ (1 + 1 / conjExp p) - conjExp p ^ 2 / (i : ℝ) ^ (1 / conjExp p) -
        (Real.log i ^ 2 - conjExp p * Real.log i + 3 / 2 * conjExp p ^ 2) /
          (2 * conjExp p * (i : ℝ) ^ (1 / conjExp p)) := by
  sorry

end Gadjev2026Hardy

