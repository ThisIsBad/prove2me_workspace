import Definitions.Def_FiniteStateContract_Equivalence_Values

open scoped NNReal

namespace FiniteStateContract.Equivalence

theorem theorem_3_7 {m l : ℕ} {T : ℝ≥0} (D : Data m l T) (a : Feedback m l)
    (hS : Setting D) (h21 : Assumption21 D) (h31 : Assumption31 D a) (κ : ℝ) :
    ∃ v : EReal, OriginalValue D κ v ∧ ForwardValue D a κ v := by sorry

end FiniteStateContract.Equivalence

