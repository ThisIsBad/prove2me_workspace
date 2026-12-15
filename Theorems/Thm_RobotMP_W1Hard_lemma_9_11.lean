import Mathlib
import Definitions.Def_RobotMP_W1Hard_Gadgets

set_option autoImplicit false

namespace RobotMP.W1Hard

open Set

/-- Lemma 9.11: for `S ⊆ {0, …, n − 1}²`, the constraint gadget (synchronizer, odometer and
tester; exposed data variables `x₁, y₁`, exposed control `c`, eight internal data variables and
six internal control variables) has an initial configuration such that: while `c = 1`, no move
changes `x₁` or `y₁`; every configuration with `c = 1` reachable from it has `(x₁, y₁) ∈ S`; and
for each `(i, j) ∈ S` some configuration with `c = 1`, `x₁ = i`, `y₁ = j` is reachable. -/
theorem lemma_9_11 (n : ℕ) (hn : 0 < n) (S : Set (ℤ × ℤ))
    (hS : S ⊆ Icc 0 ((n : ℤ) - 1) ×ˢ Icc 0 ((n : ℤ) - 1)) :
    Nat.card GadgetData = 2 + 8 ∧ Nat.card GadgetCtrl = 1 + 6 ∧
    ∃ init : GConfig GadgetData GadgetCtrl, ConstraintGadget n S init ∧
      (∀ a b : GConfig GadgetData GadgetCtrl, GStep (ConstraintGadget n S) a b →
        a.2 .c = true → b.1 .x1 = a.1 .x1 ∧ b.1 .y1 = a.1 .y1) ∧
      (∀ b : GConfig GadgetData GadgetCtrl, GReach (ConstraintGadget n S) init b →
        b.2 .c = true → (b.1 .x1, b.1 .y1) ∈ S) ∧
      (∀ p ∈ S, ∃ b : GConfig GadgetData GadgetCtrl, GReach (ConstraintGadget n S) init b ∧
        b.2 .c = true ∧ b.1 .x1 = p.1 ∧ b.1 .y1 = p.2) := by sorry

end RobotMP.W1Hard

