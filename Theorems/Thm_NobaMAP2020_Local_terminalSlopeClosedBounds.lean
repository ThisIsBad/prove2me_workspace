import Definitions.Def_NobaMAP2020_LocalModel
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false


namespace NobaMAP2020.Local


theorem terminalSlopeClosedBounds (β : ℝ) (w : ℝ → ℝ) (hw : TerminalPayoff β w) :
    (∀ x ≥ 0, rightSlope w x ∈ Icc 0 β) ∧ AntitoneOn (rightSlope w) (Ici 0) := by
  sorry
end NobaMAP2020.Local

