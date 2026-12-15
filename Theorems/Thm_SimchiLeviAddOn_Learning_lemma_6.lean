import Definitions.Def_SimchiLeviAddOn_Learning_Online

open scoped ENNReal

namespace SimchiLeviAddOn.Learning

theorem lemma_6 (X : Market) (d : Tables X) (hd : IsDemand X d)
    (hX : Operational X) (ε : ℝ) (hε : 0 < ε) (A : Controller X)
    (hA : IsAlgorithm X d ε A) (e : EventCompletion X) :
    ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ T : ℕ, 1 ≤ T →
      ENNReal.ofReal (eventRegret X d A e false T) ≤
        ENNReal.ofReal K₂ * regretScale X d ε T := by sorry

end SimchiLeviAddOn.Learning

