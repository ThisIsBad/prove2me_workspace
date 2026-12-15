import Mathlib
import Definitions.Def_SeqRankAgg_Optimality_Model

open MeasureTheory Filter
open scoped ENNReal

namespace SeqRankAgg.Optimality

theorem lemma_11 {m : ℕ} (hm : 1 ≤ m) (M : CompModel m)
    (ρ : (Fin m → ℝ) → ℝ≥0∞)
    (hA1 : A1 ρ) (hA2 : A2 ρ) (hA3 : A3 M ρ)
    (hA4 : A4 M ρ) (hA5 : A5 ρ) (hA7 : A7 M ρ)
    (θ θ' : Fin m → ℝ) (hne : θ' ≠ θ)
    (A : BanditAlgorithm.BanditPolicy (numPairs m))
    (T : Trajectory m → ℕ∞) (hT : BanditAlgorithm.IsBanditStoppingTime T)
    (τ : ℕ) (threshold : ℝ) (hthreshold : 0 < threshold) :
    BanditAlgorithm.banditTrajMeasure (bandit M θ) A
      {ω | let n := (min (T ω) (τ : ℕ∞)).untopD τ
        threshold ≤ loglikTraj M n ω θ' - loglikTraj M n ω θ} ≤
      ENNReal.ofReal (Real.exp (-threshold)) := by sorry

end SeqRankAgg.Optimality

