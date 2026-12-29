import Mathlib
import Definitions.Def_BreakingSample_Perturbed_Model
import Definitions.Def_BreakingSample_Perturbed_Sampling
import Definitions.Def_BreakingSample_Perturbed_Absorbing

namespace BreakingSample.Perturbed

/-- Lemma 5 and (44), arXiv:2005.12900v8, p. 17. -/
theorem lemma_5 :
    ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (S A : Type) [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A] [DecidableEq A]
      [Nonempty A] (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ),
      IsDiscountedMDP P r γ →
    ∀ (ω δ : ℝ) (N : ℕ), 0 < ω → ω < 1 → 0 < δ → 0 < N →
      sampleProb P N (fun x => ¬ IsSeparated (empKernel x) r γ ω) ≤ δ →
      c₀ * Real.log ((Fintype.card S : ℝ) * Fintype.card A /
        ((1 - γ) * δ * ω)) / (1 - γ) ≤ (N : ℝ) →
      sampleProb P N (fun x => ¬ ∀ π : S → A,
        IsOptimal (empKernel x) r γ π →
          ‖(fun s => value (empKernel x) r γ π s - value P r γ π s)‖ ≤
            6 * Real.sqrt (2 * Real.log
              (32 * Fintype.card S * Fintype.card A /
                ((1 - γ) ^ 3 * ω * δ)) / (N * (1 - γ) ^ 3)) ∧
          ∀ s, optValue P r γ s - value P r γ π s ≤
            12 * Real.sqrt (2 * Real.log
              (32 * Fintype.card S * Fintype.card A /
                ((1 - γ) ^ 3 * ω * δ)) / (N * (1 - γ) ^ 3))) ≤
        3 * δ := by sorry

end BreakingSample.Perturbed

