import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P35

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P35

open scoped BigOperators

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF pp.15,30, (29)--(32),(145): Steiner cut, smallest pair max-flow,
and the independently budgeted connectivity LP have equal values, with both
extrema attained. S is a set of at least two distinct vertices. -/
theorem connectivity_lp_identity {n e : ℕ} (G : EdgeGraph n (Fin e))
    (hSimple : IsSimple G) (c : Fin e → ℝ) (hc : ∀ a, 0 ≤ c a)
    (S : Finset (Fin n)) (hS : 2 ≤ S.card) :
    steinerValue G c S = connectivityValue G c S ∧
    (∃ p : TerminalPair S,
      singlePairFlowValue G c p.val.1 p.val.2 = connectivityValue G c S ∧
      ∀ q : TerminalPair S,
        singlePairFlowValue G c p.val.1 p.val.2 ≤ singlePairFlowValue G c q.val.1 q.val.2) ∧
    (∃ A, SteinerCut S A ∧ cutCapacity G c A = steinerValue G c S ∧
      ∀ B, SteinerCut S B → cutCapacity G c A ≤ cutCapacity G c B) ∧
    (∃ f, ConnectivityFeasible G c S (connectivityValue G c S) f) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P35

end

