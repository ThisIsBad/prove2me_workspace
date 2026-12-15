import Definitions.Def_BasisWeightLearning_Exact_Domain
open MeasureTheory

namespace BasisWeightLearning.Exact
def IsDensity (π : ValueFunction) : Prop :=
  MemLp π 2 intervalMeasure ∧ (∀ θ, 0 ≤ π θ) ∧
    (∫ θ, π θ ∂intervalMeasure) = 1

noncomputable def functionFrontier (Z : Set ValueFunction) : Set ValueFunction :=
  {u | u ∈ Z ∧ ∃ π : ValueFunction, IsDensity π ∧
    ∀ v ∈ Z, v ≠ u →
      (∫ θ, π θ * v θ ∂intervalMeasure) < ∫ θ, π θ * u θ ∂intervalMeasure}
end BasisWeightLearning.Exact
