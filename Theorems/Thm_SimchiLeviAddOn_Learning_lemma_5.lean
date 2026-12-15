import Definitions.Def_SimchiLeviAddOn_Learning_Online

namespace SimchiLeviAddOn.Learning

theorem lemma_5 (X : Market) (d : Tables X) (hd : IsDemand X d)
    (hX : Operational X) (ε : ℝ) (hε : 0 < ε) (A : Controller X)
    (hA : IsAlgorithm X d ε A) (e : EventCompletion X) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ T : ℕ, eventRegret X d A e true T ≤ K₁ := by sorry

end SimchiLeviAddOn.Learning

