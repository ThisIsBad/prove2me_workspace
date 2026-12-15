import Mathlib
import Definitions.Def_RobotMP_W1Hard_Gadgets

set_option autoImplicit false

namespace RobotMP.W1Hard

/-- Lemma 9.9: in the synchronizer–odometer system, a reconfiguration from
`x = (i, i, i)`, `y = (j, j, j)`, `z = (ni + j, ni + j, ni + j)` to a configuration with
`x = (i', i', i')`, `y = (j', j', j')` and `z₁ = z₂ = z₃` ends with `z₁ = z₂ = z₃ = ni' + j'`. -/
theorem lemma_9_9 (n : ℕ) (a b : GConfig OdoData OdoCtrl) (i j i' j' : ℤ)
    (hreach : GReach (SyncOdoSystem n) a b)
    (ha : a.1 .x1 = i ∧ a.1 .x2 = i ∧ a.1 .x3 = i ∧ a.1 .y1 = j ∧ a.1 .y2 = j ∧ a.1 .y3 = j ∧
      a.1 .z1 = n * i + j ∧ a.1 .z2 = n * i + j ∧ a.1 .z3 = n * i + j)
    (hb : b.1 .x1 = i' ∧ b.1 .x2 = i' ∧ b.1 .x3 = i' ∧ b.1 .y1 = j' ∧ b.1 .y2 = j' ∧
      b.1 .y3 = j' ∧ b.1 .z1 = b.1 .z2 ∧ b.1 .z2 = b.1 .z3) :
    b.1 .z1 = n * i' + j' ∧ b.1 .z2 = n * i' + j' ∧ b.1 .z3 = n * i' + j' := by sorry

end RobotMP.W1Hard

