import Definitions.Def_BasisWeightLearning_Exact_PolynomialWeights
import Definitions.Def_BasisWeightLearning_Exact_FunctionFrontier

namespace BasisWeightLearning.Exact
structure TerminalData where
  functions : Finset ValueFunction
  weight : ValueFunction → Weight

def TerminalData.Valid (B : TerminalData) : Prop :=
  B.functions.Nonempty ∧
  functionFrontier (B.functions : Set ValueFunction) = (B.functions : Set ValueFunction) ∧
  ∀ u ∈ B.functions, evaluate (B.weight u) = u

noncomputable def TerminalData.weights (B : TerminalData) : Set Weight :=
  B.weight '' (B.functions : Set ValueFunction)
end BasisWeightLearning.Exact
