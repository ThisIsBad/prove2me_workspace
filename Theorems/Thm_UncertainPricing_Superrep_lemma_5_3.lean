import Mathlib
import Definitions.Def_UncertainPricing_Superrep_Setting
import Definitions.Def_UncertainPricing_Superrep_Compact

namespace UncertainPricing.Superrep

open MeasureTheory Filter Topology BoundedContinuousFunction

theorem lemma_5_3 (T : ℝ) (hT : 0 < T) (μL μU : StieltjesFunction ℝ) (hμL : IsDistFn T μL)
    (hμU : IsDistFn T μU) (Ps : Set (Measure (Ω T)))
    (hPs : ∀ P ∈ Ps, IsMartingaleMeasure P ∧ HypLU μL μU P)
    (hHol : IsHolder T μU) (Q : Measure (Ωt T)) (hQ : Q ∈ Qset Ps μU)
    (X : Set.Icc (0 : ℝ) T → Ωt T → ℝ) (hX : IsContModif Q X) :
    IsMartingaleMeasure (lawOf Q hX) ∧ HypLU μL μU (lawOf Q hX) := by sorry

end UncertainPricing.Superrep

