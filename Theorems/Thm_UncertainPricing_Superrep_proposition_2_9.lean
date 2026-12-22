import Mathlib
import Definitions.Def_UncertainPricing_Superrep_Setting

namespace UncertainPricing.Superrep

open MeasureTheory Filter Topology BoundedContinuousFunction

theorem proposition_2_9 (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : ℝ) (hT : 0 < T) (μU : StieltjesFunction ℝ) (hμU : IsDistFn T μU)
        (Ps : Set (Measure (Ω T))) (hPs : ∀ P ∈ Ps, IsMartingaleMeasure P ∧ HypU μU P)
        (s t : Set.Icc (0 : ℝ) T), s ≤ t →
        ∃ g : Ω T → ℝ, InKOn Ps μU s t g ∧
          QS Ps (fun ω => (B t ω - B s ω) ^ (2 * n) ≤ g ω + C * (μU t - μU s) ^ n) := by sorry

end UncertainPricing.Superrep

