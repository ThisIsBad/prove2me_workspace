import Mathlib
import Definitions.Def_PersonalizedRM_RevenueGap_Model

open MeasureTheory ProbabilityTheory

namespace PersonalizedRM.RevenueGap

/-- Proposition 1, p. 17: with probability at least `1 − 1/n − 2J/(νn)`, as long as
`n ≥ 4C_ψ log(n)/(ν min(ρ,1)²)`, the revenue forecast error is at most
`C(R,ψ)/(2νρ) · J⁴(d + 1) √(log(2nJ(d + 1))/n)` simultaneously for every assortment, every price
vector in `P` and every bounded feature vector. -/
theorem proposition_1 : ∀ ψ : ℝ, 0 < ψ → ∃ Cψ : ℝ, 0 < Cψ ∧ ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n J d : ℕ) (S : Fin n → Finset (Fin J)) (z : Fin n → Ω → Fin d → ℝ)
      (price : Fin n → Ω → Fin J → ℝ) (u : Fin n → Ω → ℝ) (y : Fin n → Ω → Option (Fin J))
      (θstar : Param J d) (θhat : Ω → Param J d) (pmin ν ρ : ℝ),
      0 < n →
      Assumption1 P S z price u y θstar pmin ψ → Assumption2 P S z price ν ρ →
      l1norm θstar ≤ R →
      (∀ ω, IsConstrainedMLE R
        (negLogLik S (fun i => z i ω) (fun i => price i ω) (fun i => y i ω)) (θhat ω)) →
      4 * Cψ * Real.log n / (ν * min ρ 1 ^ 2) ≤ n →
      P {ω | ¬ ∀ Sa : Finset (Fin J), ∀ p ∈ priceBox J pmin, ∀ zz : Fin d → ℝ,
          (∀ k, |zz k| ≤ 1) →
          |revenue θstar zz Sa p - revenue (θhat ω) zz Sa p| ≤
            C / (2 * ν * ρ) * (J : ℝ) ^ 4 * ((d : ℝ) + 1) *
              Real.sqrt (Real.log (2 * (n : ℝ) * J * ((d : ℝ) + 1)) / n)}
        ≤ ENNReal.ofReal (1 / n + 2 * J / (ν * n)) := by sorry

end PersonalizedRM.RevenueGap

