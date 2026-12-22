import Mathlib
import Definitions.Def_UncertainPricing_Superrep_Setting
import Definitions.Def_UncertainPricing_Superrep_Compact

namespace UncertainPricing.Superrep

open MeasureTheory Filter Topology BoundedContinuousFunction

theorem proposition_5_2 (T : ℝ) (hT : 0 < T) (μU : StieltjesFunction ℝ) (hμU : IsDistFn T μU)
    (Ps : Set (Measure (Ω T))) (hPs : ∀ P ∈ Ps, IsMartingaleMeasure P ∧ HypU μU P)
    (hHol : IsHolder T μU) (Q : Measure (Ωt T)) (hQ : Q ∈ Qset Ps μU) :
    (∀ t, ∀ᵐ x ∂Q, Btilde t x ≠ ⊤ ∧ Btilde t x ≠ ⊥) ∧
      Martingale (fun t x => (Btilde t x).toReal) (tildeFilt T) Q ∧
      ∃ X : Set.Icc (0 : ℝ) T → Ωt T → ℝ, IsContModif Q X := by sorry

end UncertainPricing.Superrep

