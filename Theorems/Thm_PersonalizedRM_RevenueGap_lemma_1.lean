import Mathlib
import Definitions.Def_PersonalizedRM_RevenueGap_Model

open MeasureTheory ProbabilityTheory

namespace PersonalizedRM.RevenueGap

/-- Lemma 1 (Gradient Bound), p. 15: with probability at least `1 − 1/n`,
`‖∇ℓ_n(θ∗)‖_∞ ≤ √(2 log(2nJ(d + 1))/n)`. Stated as an upper bound on the (outer) measure of the
bad event. -/
theorem lemma_1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n J d : ℕ} (S : Fin n → Finset (Fin J)) (z : Fin n → Ω → Fin d → ℝ)
    (price : Fin n → Ω → Fin J → ℝ) (u : Fin n → Ω → ℝ) (y : Fin n → Ω → Option (Fin J))
    (θstar : Param J d) (pmin ψ : ℝ) (hn : 0 < n)
    (hA1 : Assumption1 P S z price u y θstar pmin ψ) :
    P {ω | ¬ ∀ j k, |fderiv ℝ (negLogLik S (fun i => z i ω) (fun i => price i ω) (fun i => y i ω))
        θstar (EuclideanSpace.single (j, k) 1)| ≤
          Real.sqrt (2 * Real.log (2 * (n : ℝ) * J * ((d : ℝ) + 1)) / n)}
      ≤ ENNReal.ofReal (1 / n) := by sorry

end PersonalizedRM.RevenueGap

