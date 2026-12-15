import Definitions.Def_MatchingWhileLearning_DEEM_Stopping

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory
open MatchingWhileLearning.DEEM

namespace MatchingWhileLearning.DEEM

theorem theorem_1 {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] (M : MatchingWhileLearning.DEEM.Model I J) (hM : Imbalance M) :
    ConfirmationValid M ∧
    ((0 < C M →
      (∀ pi : ℕ → Policy J, (∀ N, 0 < N → Feasible M N (pi N)) →
        (C M : EReal) ≤ Filter.liminf (scaled M (fun N => W M N (pi N)) false) atTop) ∧
      (∃ N0 : ℕ, 0 < N0 ∧ (∀ N, N0 ≤ N → Feasible M N (deem M N)) ∧
        Filter.limsup (scaled M (fun N => W M N (deem M N)) false) atTop ≤ (C M : EReal))) ∧
    (C M = 0 → ∃ K : ℝ, 0 ≤ K ∧ ∃ N0 : ℕ, 0 < N0 ∧
      (∀ N, N0 ≤ N → Feasible M N (deem M N)) ∧
      Filter.limsup (scaled M (fun N => W M N (deem M N)) true) atTop ≤ (K : EReal))) := by sorry

end MatchingWhileLearning.DEEM

