import Mathlib
import Definitions.Def_UncertainPricing_Superrep_Setting

namespace UncertainPricing.Superrep

open MeasureTheory Filter Topology BoundedContinuousFunction

theorem lemma_2_15 (T : ℝ) (hT : 0 < T) (μU : StieltjesFunction ℝ) (hμU : IsDistFn T μU)
    (Ps : Set (Measure (Ω T))) (hPs : ∀ P ∈ Ps, IsMartingaleMeasure P ∧ HypU μU P)
    (f : Ω T → ℝ) (hf : InL Ps f) (hf0 : QS Ps (fun ω => 0 ≤ f ω)) (hfΛ : Lam Ps μU f < ⊤) :
    (∀ P ∈ Pprime Ps, Integrable f P) ∧
      supE (Pprime Ps) f ≤ Lam Ps μU f ∧ supE Ps f ≤ supE (Pprime Ps) f := by sorry

end UncertainPricing.Superrep

