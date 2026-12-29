import Mathlib
import Definitions.Def_ViscosityPPDE_Comparison_Perron
import Definitions.Def_ViscosityPPDE_Comparison_Standing

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace ViscosityPPDE.Comparison

theorem example_2_5 {d : ℕ} {T : ℝ≥0} (u : ℝ≥0 → Omega d T 0 → ℝ) (hu : IsC0 T 0 u)
    (c : ℝ) : IsStopT T 0 (hitTime T u c) := by sorry

end ViscosityPPDE.Comparison

