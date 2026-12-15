import Definitions.Def_BasisWeightLearning_Exact_FunctionRecursion
import Definitions.Def_BasisWeightLearning_Exact_WeightRecursion
import Definitions.Def_BasisWeightLearning_Exact_Policy
open scoped BigOperators

namespace BasisWeightLearning.Exact
theorem theorem_1 {A S : Type} [Fintype A] [Nonempty A] [Fintype S] [Nonempty S]
    (T : ℕ)
    (M : HiddenModel Theta A S) (hM : M.Valid)
    (D : PolynomialData A S) (hA1 : D.Represents M)
    (B : TerminalData) (hA2 : B.Valid) :
    functionStages M B 0 = (B.functions : Set ValueFunction) ∧
    weightStages D M.discount B 0 = B.weight '' (B.functions : Set ValueFunction) ∧
    ∀ n : ℕ, n < T →
      weightStages D M.discount B (n + 1) =
        weightFrontier (⋃ a, weightAction D M.discount (weightStages D M.discount B n) a) ∧
      (∀ a : A,
        weightAction D M.discount (weightStages D M.discount B n) a =
          weightFrontier {w | ∃ next : S → Weight,
            (∀ s, next s ∈ weightStages D M.discount B n) ∧
            w = expectedWeight D a + Polynomial.C M.discount *
              ∑ s, D.probability a s * next s}) ∧
      functionStages M B (n + 1) =
        functionFrontier (evaluate '' weightStages D M.discount B (n + 1)) := by sorry
end BasisWeightLearning.Exact

