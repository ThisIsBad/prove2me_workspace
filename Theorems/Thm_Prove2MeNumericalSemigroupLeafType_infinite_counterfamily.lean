import Definitions.Def_Prove2MeNumericalSemigroupLeafType

open Prove2MeNumericalSemigroupLeafType

open scoped BigOperators

theorem Prove2MeNumericalSemigroupLeafType.infinite_counterfamily (s : ℕ) (hs : 5 ≤ s) :
    ∃ S : Set ℕ, NumericalSemigroup S ∧ Leaf S ∧
      genus S = 3*s^2-2*s+1 ∧ semigroupType S = 2*s^2-4*s+3 ∧
      proposedBound (genus S) < semigroupType S := by sorry

