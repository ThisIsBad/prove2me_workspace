import Mathlib
import Definitions.Def_QRepeaterBench_Dephasing_Model

open scoped Matrix ENNReal

namespace QRepeaterBench.Dephasing
theorem eq_95_flux_meets_coherent_information (d : ℕ) [NeZero d] (hd : 2 ≤ d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : coherentInfo d (dephasing d p) = Real.logb 2 (d : ℝ) - shannonEntropy (weight d p) ∧ reverseCoherentInfo d (dephasing d p) = coherentInfo d (dephasing d p) ∧ flux d (dephasing d p) ≤ ENNReal.ofReal (Real.logb 2 (d : ℝ) - shannonEntropy (weight d p)) := by sorry
end QRepeaterBench.Dephasing

