import Mathlib
import Definitions.Def_ConstrainedQueueing_MaxThroughput_MarkovChain
import Definitions.Def_ConstrainedQueueing_MaxThroughput_Model

namespace ConstrainedQueueing.MaxThroughput

/-- (A.6)–(A.7), proof of Lemma 3.2 (p. 1945): for `V(x) = ∑_{(l,j)} x_{lj}^2`, under a `π₀` rule and
an admissible arrival law with mean in `C′`, the one-step drift is finite everywhere and is
`< -ε` wherever `V(x) ≥ b`, for some `b > 0`. -/
theorem drift_A6_A7 {L N J : ℕ} (net : Network L N J) (hC1 : C1 net)
    (hempty : (∅ : Finset (Fin N)) ∈ net.S) (hsingle : ∀ i : Fin N, ({i} : Finset (Fin N)) ∈ net.S)
    (hm : ∀ i, 0 < net.m i ∧ net.m i ≤ 1) (hC2 : C2 net)
    (g : (QIdx net → ℕ) → MultiAct N J) (hg : IsPi0Rule net g)
    (α : ArrivalLaw net) (hα : Admissible α) (ha : meanRate α ∈ Cprime net)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧
      (∀ x : QIdx net → ℕ,
        Summable (fun y => (transProb net g α x y).toReal * ∑ p, ((y p : ℝ)) ^ 2)) ∧
      ∀ x : QIdx net → ℕ, b ≤ ∑ p, ((x p : ℝ)) ^ 2 →
        (∑' y, (transProb net g α x y).toReal * ∑ p, ((y p : ℝ)) ^ 2)
          - ∑ p, ((x p : ℝ)) ^ 2 < -ε := by sorry

end ConstrainedQueueing.MaxThroughput

