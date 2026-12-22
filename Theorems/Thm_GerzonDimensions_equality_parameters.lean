import Definitions.Def_GerzonDimensions_Realizes

namespace GerzonDimensions

theorem equality_parameters (d : ℕ) (a : ℝ) (hd : 3 < d)
    (h : Realizes d (d * (d + 1) / 2) a) :
    ∃ q : ℕ, 3 ≤ q ∧ Odd q ∧ d + 2 = q ^ 2 ∧
      a = 1 / (q : ℝ) := by sorry

end GerzonDimensions

