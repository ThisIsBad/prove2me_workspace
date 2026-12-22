import Mathlib.Analysis.InnerProductSpace.PiL2

def GerzonDimensions_Realizes (d n : ℕ) (a : ℝ) : Prop :=
  0 ≤ a ∧ a < 1 ∧
    ∃ x : Fin n → EuclideanSpace ℝ (Fin d),
      (∀ i, ‖x i‖ = 1) ∧
      ∀ i j, i ≠ j → |inner ℝ (x i) (x j)| = a

abbrev GerzonDimensions.Realizes := GerzonDimensions_Realizes