import Definitions.Def_MatchingWhileLearning_DEEM_Stopping

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory
open MatchingWhileLearning.DEEM

namespace MatchingWhileLearning.DEEM

theorem proposition_4 {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] (M : MatchingWhileLearning.DEEM.Model I J) (hM : Imbalance M) :
    ConfirmationValid M ∧
    (∃ N0 : ℕ, 0 < N0 ∧ ∀ N, N0 ≤ N → ∃ y : Routing I J, ExploitFeasible M N y) := by sorry

end MatchingWhileLearning.DEEM

