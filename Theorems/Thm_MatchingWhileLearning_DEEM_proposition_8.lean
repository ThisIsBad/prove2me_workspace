import Definitions.Def_MatchingWhileLearning_DEEM_Stopping

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory
open MatchingWhileLearning.DEEM

namespace MatchingWhileLearning.DEEM

theorem proposition_8 {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] (M : MatchingWhileLearning.DEEM.Model I J) (hM : Imbalance M) :
    ConfirmationValid M ∧
    (Filter.limsup (scaled M (fun N => W M N (deem M N)) false) atTop ≤ (C M : EReal) ∧
    ((∀ i i', ¬ Difficult M i i') → ∃ K : ℝ, 0 < K ∧
      Filter.limsup (scaled M (fun N => W M N (deem M N)) true) atTop ≤ (K : EReal))) := by sorry

end MatchingWhileLearning.DEEM

