import Definitions.Def_FiniteStateContract_Equivalence_BSDE

open MeasureTheory
open scoped NNReal

namespace FiniteStateContract.Equivalence

theorem lemma_3_4 {m l : ℕ} {T : ℝ≥0} (D : Data m l T) (a : Feedback m l)
    (hS : Setting D) (h21 : Assumption21 D) (h31 : Assumption31 D a)
    (K : Contract m T) (hK : IsContract D K) (α : Proc m T (Action l))
    (hα : IsControl D α) (p : Flow m) (hp : IsFlow (T := T) p) :
    ((∃ Y Z, Backward D K (frozenDriver D K α p) Y Z) ∧
      UniqueBackward D K (frozenDriver D K α p) ∧
      ∀ Y Z, Backward D K (frozenDriver D K α p) Y Z →
        ∃ v, IntegralValue D.P (fun ω => (Y 0 ω : EReal)) v ∧ AgentCost D K α p v) ∧
    ((∃ Y Z, Backward D K (optimizedDriver D a K.r p) Y Z) ∧
      UniqueBackward D K (optimizedDriver D a K.r p) ∧
      ∀ Y Z, Backward D K (optimizedDriver D a K.r p) Y Z →
        ∃ v, IntegralValue D.P (fun ω => (Y 0 ω : EReal)) v ∧
          InfimumValue (IsControl D) (fun β c => AgentCost D K β p c) v ∧
          Optimal D K (feedbackControl a Z p) p ∧
          AgentCost D K (feedbackControl a Z p) p v) := by sorry

end FiniteStateContract.Equivalence

