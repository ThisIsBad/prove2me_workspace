import Mathlib
import Definitions.Def_UncertainPricing_Superrep_Setting

namespace UncertainPricing.Superrep

open MeasureTheory Filter Topology BoundedContinuousFunction

theorem lemma_2_14 (T : ℝ) (hT : 0 < T) (μU : StieltjesFunction ℝ) (hμU : IsDistFn T μU)
    (Ps : Set (Measure (Ω T))) (hPs : ∀ P ∈ Ps, IsMartingaleMeasure P ∧ HypU μU P)
    (hPne : Ps.Nonempty) (hHol : IsHolder T μU) (t : Set.Icc (0 : ℝ) T)
    (q : Ω T → ℝ) (hq : InL Ps q) (hqA : ∀ P ∈ Ps, ∀ A, IsQuadVar P A → q =ᵐ[P] A t) :
    Tendsto (fun n : ℕ => Lam Ps μU (fun ω =>
      ((∑ i ∈ Finset.range n,
        (evalR ω ((i + 1 : ℕ) * (t : ℝ) / n) - evalR ω ((i : ℕ) * (t : ℝ) / n)) ^ 2) - q ω) ^ 2))
      atTop (𝓝 0) := by sorry

end UncertainPricing.Superrep

