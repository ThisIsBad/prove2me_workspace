import Mathlib
open scoped BigOperators

namespace BasisWeightLearning.Exact
noncomputable def vectorFrontier {n : ℕ} (Z : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {z | z ∈ Z ∧ ∃ ρ : Fin n → ℝ,
    (∀ i, 0 ≤ ρ i) ∧ (∑ i, ρ i) = 1 ∧
    ∀ y ∈ Z, y ≠ z → (∑ i, ρ i * y i) < ∑ i, ρ i * z i}
end BasisWeightLearning.Exact
