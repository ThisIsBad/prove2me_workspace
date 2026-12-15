import Definitions.Def_SimchiLeviAddOn_Learning_Online

namespace SimchiLeviAddOn.Learning

theorem theorem_2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Market) (d : Tables X), IsDemand X d → Operational X →
      ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℕ, 2 ≤ T₀ ∧
        ∀ A : Controller X, IsAlgorithm X d ε A → ∀ T : ℕ, T₀ ≤ T →
          ENNReal.ofReal (regret X d A T) ≤
            ENNReal.ofReal C * regretScale X d ε T := by sorry

end SimchiLeviAddOn.Learning

