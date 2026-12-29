import Mathlib
import Definitions.Def_BreakingSample_Perturbed_Model
import Definitions.Def_BreakingSample_Perturbed_Sampling

namespace BreakingSample.Perturbed

/-- Lemma 1 and (31), arXiv:2005.12900v8, p. 13: the chain `‖V̂^π − V^π‖∞ ≤ (instance-dependent bound) ≤ 6√(…)`,
both links as printed. -/
theorem lemma_1 {S A : Type} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A] [DecidableEq A]
    [Nonempty A] (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ) (π : S → A)
    (δ : ℝ) (N : ℕ) (hM : IsDiscountedMDP P r γ) (hδ : 0 < δ ∧ δ < 1)
    (hN : 32 * (Real.exp 1) ^ 2 / (1 - γ) *
      Real.log (4 * Fintype.card S * Real.log (Real.exp 1 / (1 - γ)) / δ) ≤ (N : ℝ)) :
    sampleProb P N (fun x => ¬
      (‖(fun s => value (empKernel x) r γ π s - value P r γ π s)‖ ≤
        4 * γ * Real.sqrt (2 * Real.log
          (4 * Fintype.card S * Real.log (Real.exp 1 / (1 - γ)) / δ) / N) *
          ‖Matrix.mulVec (resolvent P γ π)
            (fun s => Real.sqrt (varPi P π (fun s' => value P r γ π s') s))‖ +
        (2 * γ * Real.log
          (4 * Fintype.card S * Real.log (Real.exp 1 / (1 - γ)) / δ) /
          ((1 - γ) * N)) * ‖(fun s => value P r γ π s)‖ ∧
       4 * γ * Real.sqrt (2 * Real.log
          (4 * Fintype.card S * Real.log (Real.exp 1 / (1 - γ)) / δ) / N) *
          ‖Matrix.mulVec (resolvent P γ π)
            (fun s => Real.sqrt (varPi P π (fun s' => value P r γ π s') s))‖ +
        (2 * γ * Real.log
          (4 * Fintype.card S * Real.log (Real.exp 1 / (1 - γ)) / δ) /
          ((1 - γ) * N)) * ‖(fun s => value P r γ π s)‖ ≤
        6 * Real.sqrt (2 * Real.log
          (4 * Fintype.card S * Real.log (Real.exp 1 / (1 - γ)) / δ) /
          (N * (1 - γ) ^ 3)))) ≤ δ := by sorry

end BreakingSample.Perturbed

