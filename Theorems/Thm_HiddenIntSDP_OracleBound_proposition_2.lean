import Mathlib
import Definitions.Def_HighDimProb_Deviations_SubgaussianVectorNorm_v2
import Definitions.Def_HiddenIntSDP_OracleBound_Proof

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace HiddenIntSDP.OracleBound

/-- Fei–Chen, Proposition 2, p. 18. The matrix norm is the spectral operator norm. -/
theorem proposition_2 :
    (∀ (n k d : ℕ), 4 ≤ n → 2 ≤ k →
      ∀ (sig : Fin n → Fin k), Balanced n k sig →
      ∀ (g : Fin n → EuclideanSpace ℝ (Fin d))
        (Y : Matrix (Fin n) (Fin n) ℝ), SDPFeasible n k Y →
        S2 sig g Y ≤ (gamma sig Y / ell n k) * ‖Gmat g‖ ^ 2) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (n k d : ℕ), 4 ≤ n → 2 ≤ k →
    ∀ (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k), Balanced n k sig →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (g : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (τ : ℝ), 0 < τ →
      (∀ i, Measurable (g i)) → ProbabilityTheory.iIndepFun g P →
      (∀ i, ∫ ω, g i ω ∂P = 0) →
      (∀ i, HighDimProb.Deviations.subgaussianVectorNorm P (g i) ≤ ENNReal.ofReal τ) →
      C * k * (d / n + 1 : ℝ) ≤ (minSep mu / τ) ^ 2 →
        ∃ E : Set Ω, MeasurableSet E ∧
          1 - Real.exp (-(n : ℝ) / 2) ≤ (P E).toReal ∧
          ∀ ω ∈ E, ∀ Y : Matrix (Fin n) (Fin n) ℝ,
            SDPFeasible n k Y →
            (gamma sig Y / ell n k) * ‖Gmat (fun i => g i ω)‖ ^ 2 ≤
              (1 / 100 : ℝ) * minSep mu ^ 2 * gamma sig Y := by sorry

end HiddenIntSDP.OracleBound

