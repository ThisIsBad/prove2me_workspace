import Mathlib
import Definitions.Def_QRepeaterBench_Dephasing_Model

open scoped Matrix ENNReal

namespace QRepeaterBench.Dephasing
theorem eq_94 (d : ℕ) [NeZero d] (hd : 2 ≤ d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : flux d (dephasing d p) ≤ QAlgorithms.Papers.Independent.Information100.P54.relativeEntropyBits (choi d (dephasing d p)) (sigmaTilde d p) ∧ QAlgorithms.Papers.Independent.Information100.P54.relativeEntropyBits (choi d (dephasing d p)) (sigmaTilde d p) = ENNReal.ofReal (Real.logb 2 (d : ℝ) - shannonEntropy (weight d p)) := by sorry
end QRepeaterBench.Dephasing

