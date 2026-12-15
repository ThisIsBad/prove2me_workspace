import Mathlib
import Definitions.Def_RobotMP_W1Hard_Gadgets

set_option autoImplicit false

namespace RobotMP.W1Hard

/-- Lemma 9.7: a synchronizer reconfiguration that keeps `q = 0` between balanced
configurations preserves `i − j`. -/
theorem lemma_9_7 (n : ℕ) (a b : GConfig SyncData SyncCtrl) (i j i' j' : ℤ)
    (hreach : GReach (fun s => SyncSystem n s ∧ s.2 .q = false) a b)
    (ha : a.1 .y1 = i ∧ a.1 .y2 = i ∧ a.1 .y3 = i ∧ a.1 .z1 = j ∧ a.1 .z2 = j ∧ a.1 .z3 = j)
    (hb : b.1 .y1 = i' ∧ b.1 .y2 = i' ∧ b.1 .y3 = i' ∧ b.1 .z1 = j' ∧ b.1 .z2 = j' ∧
      b.1 .z3 = j') :
    i - j = i' - j' := by sorry

end RobotMP.W1Hard

