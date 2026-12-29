import Mathlib
import Definitions.Def_HighDimProb_Deviations_SubgaussianVectorNorm_v2
import Definitions.Def_HiddenIntSDP_OracleBound_Proof

open MeasureTheory ProbabilityTheory

namespace HiddenIntSDP.OracleBound

/-- Fei–Chen, Proposition 1, p. 18. -/
theorem proposition_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ (n k d : ℕ), 4 ≤ n → 2 ≤ k →
    ∀ (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k), Balanced n k sig →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (g : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (τ : ℝ), 0 < τ →
      (∀ i, Measurable (g i)) → ProbabilityTheory.iIndepFun g P →
      (∀ i, ∫ ω, g i ω ∂P = 0) →
      (∀ i, HighDimProb.Deviations.subgaussianVectorNorm P (g i) ≤ ENNReal.ofReal τ) →
      C * (Real.sqrt ((k * d / n : ℝ) * Real.log n) +
        Real.sqrt ((k : ℝ) / n) * Real.log n + k * d / n) ≤ (minSep mu / τ) ^ 2 →
      ∃ E : Set Ω, MeasurableSet E ∧
        1 - (n : ℝ) ^ (-(8 : ℝ)) ≤ (P E).toReal ∧
        ∀ ω ∈ E, ∀ Y : Matrix (Fin n) (Fin n) ℝ,
          IsSDPOpt n k (distMat (fun i => mu (sig i) + g i ω)) Y →
          S1 sig (fun i => g i ω) Y ≤
            (1 / 100 : ℝ) * minSep mu ^ 2 * gamma sig Y := by sorry

end HiddenIntSDP.OracleBound

