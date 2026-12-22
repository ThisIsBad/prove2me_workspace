import Mathlib
import Definitions.Def_UncertainPricing_Superrep_Setting

namespace UncertainPricing.Superrep

open MeasureTheory Filter Topology BoundedContinuousFunction

theorem lemma_2_10 (T : ℝ) (hT : 0 < T) (μU : StieltjesFunction ℝ) (hμU : IsDistFn T μU)
    (Ps : Set (Measure (Ω T))) (hPs : ∀ P ∈ Ps, IsMartingaleMeasure P ∧ HypU μU P)
    (t : Set.Icc (0 : ℝ) T) :
    ∃ q : Ω T → ℝ, InL Ps q ∧ (∀ P ∈ Ps, ∀ A, IsQuadVar P A → q =ᵐ[P] A t) ∧
      QS Ps (fun ω => q ω ≤ μU t) := by sorry

end UncertainPricing.Superrep

