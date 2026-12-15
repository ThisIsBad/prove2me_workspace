import Definitions.Def_MatchingWhileLearning_DEEM_Stopping

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory
open MatchingWhileLearning.DEEM

namespace MatchingWhileLearning.DEEM

theorem proposition_7 {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] (M : MatchingWhileLearning.DEEM.Model I J) (hM : Imbalance M) :
    ConfirmationValid M ∧
    ((∀ y : ℕ → Routing I J, (∀ N, 0 < N → Supported M (y N)) →
      Filter.limsup (scaled M (fun N => relaxedW M N (withExploit M N (y N))) false) atTop ≤ (C M : EReal)) ∧
    (C M = 0 → ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℕ → Routing I J,
      (∀ N, 0 < N → Supported M (y N)) →
      Filter.limsup (scaled M (fun N => relaxedW M N (withExploit M N (y N))) true) atTop ≤ (K : EReal))) := by sorry

end MatchingWhileLearning.DEEM

