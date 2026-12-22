import Mathlib
import Definitions.Def_PersonalizedRM_RevenueGap_Model

open MeasureTheory ProbabilityTheory

namespace PersonalizedRM.RevenueGap

/-- Lemma 2 (Strong Convexity), p. 16, corrected: with probability at least `1 − 2J/(νn)` the
negative log-likelihood is strongly convex on the ℓ1 ball `‖θ‖₁ ≤ R` with parameter
`η = exp(−R)νρ / (2[1 + exp(−R) + (J − 1) exp(R)]²)` of (6). Besides the printed threshold
`n ≥ 4C_ψ log(νn)/(ν min(ρ,1)²)` it assumes `νn ≥ 4C_ψ J(d + 1)/min(ρ,1)²`, without which the
printed statement fails when `d + 1 > n`. -/
theorem lemma_2 : ∀ ψ : ℝ, 0 < ψ → ∃ Cψ : ℝ, 0 < Cψ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n J d : ℕ) (S : Fin n → Finset (Fin J)) (z : Fin n → Ω → Fin d → ℝ)
      (price : Fin n → Ω → Fin J → ℝ) (u : Fin n → Ω → ℝ) (y : Fin n → Ω → Option (Fin J))
      (θstar : Param J d) (pmin ν ρ R : ℝ),
      0 < n → 0 < R →
      Assumption1 P S z price u y θstar pmin ψ → Assumption2 P S z price ν ρ →
      4 * Cψ * Real.log (ν * n) / (ν * min ρ 1 ^ 2) ≤ n →
      4 * Cψ * ((J : ℝ) * ((d : ℝ) + 1)) / min ρ 1 ^ 2 ≤ ν * n →
      P {ω | ¬ StrongConvexOn {θ : Param J d | l1norm θ ≤ R} (etaSC J R ν ρ)
          (negLogLik S (fun i => z i ω) (fun i => price i ω) (fun i => y i ω))}
        ≤ ENNReal.ofReal (2 * J / (ν * n)) := by sorry

end PersonalizedRM.RevenueGap

