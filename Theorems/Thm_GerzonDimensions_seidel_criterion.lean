import Definitions.Def_GerzonDimensions_Realizes

namespace GerzonDimensions

theorem seidel_criterion (d q : ℕ) (hq : 3 ≤ q) (ho : Odd q)
    (hd : d + 2 = q ^ 2) :
    let n := d * (d + 1) / 2
    Realizes d n (1 / (q : ℝ)) ↔
      ∃ S : Fin n → Fin n → ℤ,
        (∀ i, S i i = 0) ∧
        (∀ i j, S i j = S j i) ∧
        (∀ i j, i ≠ j → S i j = 1 ∨ S i j = -1) ∧
        ∀ i j, 2 * (∑ k, S i k * S k j) =
          (q : ℤ) * ((d : ℤ) - 3) * S i j +
          (if i = j then 2 * ((n : ℤ) - 1) else 0) := by sorry

end GerzonDimensions

