import Mathlib
import Definitions.Def_RobotMP_W1Hard_Gadgets

set_option autoImplicit false

namespace RobotMP.W1Hard

/-- Lemma 9.8: keeping `c = 0`, from `(x₁, x₂, x₃) = (i, i, i)` with `i ≤ n − 2`,
`(y₁, y₂, y₃) = (n, n, n)` and `z₁ = z₂ = z₃`, the synchronizer–odometer system reaches
`(x₁, x₂, x₃) = (i + 1, i + 1, i + 1)`, `(y₁, y₂, y₃) = (0, 0, 0)` without ever changing
`z₁, z₂, z₃`. -/
theorem lemma_9_8 (n : ℕ) (a : GConfig OdoData OdoCtrl) (i : ℤ)
    (ha : SyncOdoSystem n a) (hc : a.2 .c = false)
    (hx : a.1 .x1 = i ∧ a.1 .x2 = i ∧ a.1 .x3 = i) (hi : i ≤ (n : ℤ) - 2)
    (hy : a.1 .y1 = n ∧ a.1 .y2 = n ∧ a.1 .y3 = n)
    (hz : a.1 .z1 = a.1 .z2 ∧ a.1 .z2 = a.1 .z3) :
    ∃ b : GConfig OdoData OdoCtrl,
      GReach (fun s => SyncOdoSystem n s ∧ s.2 .c = false ∧
        s.1 .z1 = a.1 .z1 ∧ s.1 .z2 = a.1 .z2 ∧ s.1 .z3 = a.1 .z3) a b ∧
      b.1 .x1 = i + 1 ∧ b.1 .x2 = i + 1 ∧ b.1 .x3 = i + 1 ∧
      b.1 .y1 = 0 ∧ b.1 .y2 = 0 ∧ b.1 .y3 = 0 := by sorry

end RobotMP.W1Hard

