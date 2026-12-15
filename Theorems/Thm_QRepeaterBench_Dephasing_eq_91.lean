import Mathlib
import Definitions.Def_QRepeaterBench_Dephasing_Model

open scoped Matrix ENNReal

namespace QRepeaterBench.Dephasing
theorem eq_91 (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : QAlgorithms.vnEntropy (choi d (dephasing d p)) = shannonEntropy (weight d p) := by sorry
end QRepeaterBench.Dephasing

