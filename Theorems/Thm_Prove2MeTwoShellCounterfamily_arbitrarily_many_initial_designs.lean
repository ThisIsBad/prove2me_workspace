import Definitions.Def_Prove2MeTwoShellCounterfamily

open Prove2MeTwoShellCounterfamily

open scoped BigOperators

theorem Prove2MeTwoShellCounterfamily.arbitrarily_many_initial_designs (k : ℕ) (hk : 0 < k) :
    (∀ r : ℕ, 0 < r → r < 4*k+1 →
      ((shell (4*k+2) r).Nonempty ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ r = 4*j)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ k → IsDesign (4*k+2) (4*j)) ∧
    (shell (4*k+2) (4*k+1)).Nonempty ∧ ¬ IsDesign (4*k+2) (4*k+1) := by sorry

