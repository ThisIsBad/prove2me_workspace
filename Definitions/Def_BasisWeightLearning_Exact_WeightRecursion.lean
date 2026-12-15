import Definitions.Def_BasisWeightLearning_Exact_PolynomialData
import Definitions.Def_BasisWeightLearning_Exact_TerminalData
open scoped BigOperators

namespace BasisWeightLearning.Exact
noncomputable def weightAction {A S : Type} [Fintype S]
    (D : PolynomialData A S) (δ : ℝ) (W : Set Weight) (a : A) : Set Weight :=
  weightFrontier {w | ∃ next : S → Weight,
    (∀ s, next s ∈ W) ∧
    w = expectedWeight D a + Polynomial.C δ * ∑ s, D.probability a s * next s}

noncomputable def weightStages {A S : Type} [Fintype S]
    (D : PolynomialData A S) (δ : ℝ) (B : TerminalData) : ℕ → Set Weight
  | 0 => B.weights
  | n + 1 => weightFrontier (⋃ a, weightAction D δ (weightStages D δ B n) a)
end BasisWeightLearning.Exact
