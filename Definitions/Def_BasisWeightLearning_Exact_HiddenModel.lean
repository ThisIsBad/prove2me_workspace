import Mathlib

namespace BasisWeightLearning.Exact
structure HiddenModel (Θ A S : Type) where
  probability : A → S → Θ → ℝ
  reward : A → S → Θ → ℝ
  discount : ℝ

def HiddenModel.Valid {Θ A S : Type} [Fintype S] (M : HiddenModel Θ A S) : Prop :=
  0 < M.discount ∧ M.discount ≤ 1 ∧
  (∀ a s θ, 0 ≤ M.probability a s θ) ∧
  (∀ a θ, ∑ s, M.probability a s θ = 1)
end BasisWeightLearning.Exact
