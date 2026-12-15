import Definitions.Def_GaoCascadePricing_UCB_Algorithm

namespace GaoCascadePricing.UCB

theorem theorem_1 :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (J K : ℕ) (M : Market J K) (π : Policy J K), IsUCBCascade M π →
      ∀ (θ : Cascade J K), θ.Valid → ∀ (T : ℕ), 0 < T →
        ENNReal.ofReal (regret M θ π T) ≤
          ENNReal.ofReal (C₁ * largestPrice M * J * K) +
          ENNReal.ofReal C₂ * regretCoefficient θ *
          ENNReal.ofReal (largestPrice M * (J : ℝ) ^ 2 *
            Real.sqrt ((K : ℝ) * T * Real.log T)) := by sorry

end GaoCascadePricing.UCB

