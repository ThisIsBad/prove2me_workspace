import Definitions.Def_MatchingWhileLearning_DEEM_Stopping

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory
open MatchingWhileLearning.DEEM

namespace MatchingWhileLearning.DEEM

theorem proposition_6 {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] (M : MatchingWhileLearning.DEEM.Model I J) (hM : Imbalance M) :
    RatioAttained M ∧
    ((C M : EReal) ≤ Filter.limsup (scaled M (optimalW M) false) atTop) := by sorry

end MatchingWhileLearning.DEEM

