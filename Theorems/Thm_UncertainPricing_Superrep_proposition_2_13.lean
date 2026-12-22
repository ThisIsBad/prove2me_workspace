import Mathlib
import Definitions.Def_UncertainPricing_Superrep_Setting

namespace UncertainPricing.Superrep

open MeasureTheory Filter Topology BoundedContinuousFunction

theorem proposition_2_13 (T : ℝ) (hT : 0 < T) (μU : StieltjesFunction ℝ) (hμU : IsDistFn T μU)
    (Ps : Set (Measure (Ω T))) (hPs : ∀ P ∈ Ps, IsMartingaleMeasure P ∧ HypU μU P)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ s t : Set.Icc (0 : ℝ) T, s ≤ t →
      Lam Ps μU (fun ω => (B t ω - B s ω) ^ (2 * n)) ≤
        ((C * (μU t - μU s) ^ n : ℝ) : EReal) := by sorry

end UncertainPricing.Superrep

