import Mathlib
import Definitions.Def_RobotMP_W1Hard_Gadgets

set_option autoImplicit false

namespace RobotMP.W1Hard

/-- Lemma 9.6: with `c = 0` and `q = 0` held, the synchronizer moves the `y`-block and the
`z`-block together (any balanced configuration with the same `j − i` is reachable); with `c = 0`
and `q = 1` held, the `y`-block moves alone while the `z`-block keeps its value. -/
theorem lemma_9_6 (n : ℕ) :
    (∀ (a b : GConfig SyncData SyncCtrl) (i j i' j' : ℤ),
      SyncSystem n a → a.2 .c = false → a.2 .q = false →
      a.1 .y1 = i → a.1 .y2 = i → a.1 .y3 = i → a.1 .z1 = j → a.1 .z2 = j → a.1 .z3 = j →
      SyncSystem n b → b.2 .c = false → b.2 .q = false →
      b.1 .y1 = i' → b.1 .y2 = i' → b.1 .y3 = i' → b.1 .z1 = j' → b.1 .z2 = j' →
      b.1 .z3 = j' → j' - i' = j - i →
      GReach (fun s => SyncSystem n s ∧ s.2 .c = false ∧ s.2 .q = false) a b) ∧
    (∀ (a b : GConfig SyncData SyncCtrl) (i j i' : ℤ),
      SyncSystem n a → a.2 .c = false → a.2 .q = true →
      a.1 .y1 = i → a.1 .y2 = i → a.1 .y3 = i → a.1 .z1 = j → a.1 .z2 = j → a.1 .z3 = j →
      SyncSystem n b → b.2 .c = false → b.2 .q = true →
      b.1 .y1 = i' → b.1 .y2 = i' → b.1 .y3 = i' → b.1 .z1 = j → b.1 .z2 = j →
      b.1 .z3 = j →
      GReach (fun s => SyncSystem n s ∧ s.2 .c = false ∧ s.2 .q = true) a b) := by sorry

end RobotMP.W1Hard

