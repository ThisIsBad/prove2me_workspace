import Definitions.Def_BasisWeightLearning_Exact_ExpectedReward
import Definitions.Def_BasisWeightLearning_Exact_FunctionFrontier
import Definitions.Def_BasisWeightLearning_Exact_TerminalData
open scoped BigOperators

namespace BasisWeightLearning.Exact
noncomputable def functionAction {A S : Type} [Fintype S]
    (M : HiddenModel Theta A S) (U : Set ValueFunction) (a : A) : Set ValueFunction :=
  functionFrontier {u | ∃ next : S → ValueFunction,
    (∀ s, next s ∈ U) ∧
    u = fun θ => expectedReward M a θ +
      M.discount * ∑ s, M.probability a s θ * next s θ}

noncomputable def functionStages {A S : Type} [Fintype S]
    (M : HiddenModel Theta A S) (B : TerminalData) : ℕ → Set ValueFunction
  | 0 => (B.functions : Set ValueFunction)
  | n + 1 => functionFrontier (⋃ a, functionAction M (functionStages M B n) a)
end BasisWeightLearning.Exact
