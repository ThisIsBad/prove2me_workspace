import Mathlib
import Definitions.Def_HighDimProb_Deviations_SubgaussianVectorNorm_v2
import Definitions.Def_HiddenIntSDP_OracleBound_Model

open MeasureTheory ProbabilityTheory

namespace HiddenIntSDP.OracleBound

/-- Fei–Chen, Theorem 1, p. 10: the relative SDP error is at most twice the
relative worst-case Oracle IP error under the stated SNR condition. -/
theorem theorem_1 :
    ∃ Cs : ℝ, 0 < Cs ∧ ∃ C : ℝ, 1 ≤ C ∧
    ∀ (n k d : ℕ), 4 ≤ n → 2 ≤ k →
    ∀ (mu : Fin k → EuclideanSpace ℝ (Fin d)) (sig : Fin n → Fin k), Balanced n k sig →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (g : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (τ : ℝ), 0 < τ →
      (∀ i, Measurable (g i)) → ProbabilityTheory.iIndepFun g P →
      (∀ i, ∫ ω, g i ω ∂P = 0) →
      (∀ i, HighDimProb.Deviations.subgaussianVectorNorm P (g i) ≤ ENNReal.ofReal τ) →
      Cs * (Real.sqrt ((k * d / n : ℝ) * Real.log n) + k * d / n + k) ≤
        (minSep mu / τ) ^ 2 →
      ∃ E : Set Ω, MeasurableSet E ∧
        1 - (n : ℝ) ^ (-C) - 2 * Real.exp (-(n : ℝ)) ≤ (P E).toReal ∧
        ∀ ω ∈ E, ∀ Y : Matrix (Fin n) (Fin n) ℝ,
          IsSDPOpt n k (distMat (fun i => mu (sig i) + g i ω)) Y →
          ∃ F, IsAssignment F ∧
            eta mu sig (fun i => g i ω) F ≤ eta mu sig (fun i => g i ω) (Fstar sig) ∧
            l1 (Y - Ystar sig) / l1 (Ystar sig) ≤
              2 * (l1 (F - Fstar sig) / l1 (Fstar sig)) := by sorry

end HiddenIntSDP.OracleBound

