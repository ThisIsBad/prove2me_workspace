import Definitions.Def_BasisWeightLearning_Exact_HiddenModel
open scoped BigOperators

namespace BasisWeightLearning.Exact
noncomputable def expectedReward {Θ A S : Type} [Fintype S]
    (M : HiddenModel Θ A S) (a : A) : Θ → ℝ :=
  fun θ => ∑ s, M.probability a s θ * M.reward a s θ
end BasisWeightLearning.Exact
