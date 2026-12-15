import Definitions.Def_BasisWeightLearning_Exact_PolynomialWeights
import Definitions.Def_BasisWeightLearning_Exact_HiddenModel
open scoped BigOperators

namespace BasisWeightLearning.Exact
structure PolynomialData (A S : Type) where
  probability : A → S → Weight
  reward : A → S → Weight

def PolynomialData.Represents {A S : Type} (D : PolynomialData A S)
    (M : HiddenModel Theta A S) : Prop :=
  (∀ a s, evaluate (D.probability a s) = M.probability a s) ∧
  (∀ a s, evaluate (D.reward a s) = M.reward a s)

noncomputable def expectedWeight {A S : Type} [Fintype S]
    (D : PolynomialData A S) (a : A) : Weight :=
  ∑ s, D.probability a s * D.reward a s
end BasisWeightLearning.Exact
