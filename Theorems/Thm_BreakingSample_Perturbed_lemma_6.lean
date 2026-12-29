import Mathlib
import Definitions.Def_BreakingSample_Perturbed_Model
import Definitions.Def_BreakingSample_Perturbed_Sampling

namespace BreakingSample.Perturbed

open MeasureTheory

/-- Lemma 6 and (46), arXiv:2005.12900v8, p. 17, for any fixed kernel. -/
theorem lemma_6 {S A : Type} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A] [DecidableEq A]
    [Nonempty A] (P : S → A → S → ℝ) (r : S → A → ℝ) (γ ξ δ : ℝ)
    (hM : IsDiscountedMDP P r γ) (hξ : 0 < ξ) (hδ : 0 < δ) :
    unifCube S A ξ {ζ | ¬ ∀ π : S → A,
      IsOptimal P (fun s a => r s a + ζ s a) γ π →
      ∀ s a, a ≠ π s →
        optQ P (fun s a => r s a + ζ s a) γ s a +
          ξ * δ * (1 - γ) / (3 * Fintype.card S * (Fintype.card A : ℝ) ^ 2) <
        optQ P (fun s a => r s a + ζ s a) γ s (π s)} ≤
      ENNReal.ofReal δ := by sorry

end BreakingSample.Perturbed

