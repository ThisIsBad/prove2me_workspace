import Mathlib

namespace BasisWeightLearning.Exact
abbrev Theta := Set.Icc (0 : ℝ) 1
abbrev ValueFunction := Theta → ℝ
noncomputable def intervalMeasure : MeasureTheory.Measure Theta :=
  MeasureTheory.Measure.comap (fun x : Theta => (x : ℝ)) MeasureTheory.volume
end BasisWeightLearning.Exact
