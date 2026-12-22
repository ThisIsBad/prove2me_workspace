import Definitions.Def_GerzonDimensions_Realizes
import Mathlib.Data.Set.Finite.Basic

namespace GerzonDimensions

theorem infinitely_many_exclusions :
    Set.Infinite {q : ℕ | 3 ≤ q ∧ Odd q ∧
      let d := q ^ 2 - 2
      ¬ ∃ a : ℝ, Realizes d (d * (d + 1) / 2) a} := by sorry

end GerzonDimensions

