import Definitions.Def_QAlgorithms_Papers_Independent_Intake100_P37

noncomputable section

namespace QAlgorithms.Papers.Independent.Intake100.P37

open QAlgorithms

open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF p.10 Eq.(B3) and following paragraph: binomial emission statistics,
short-time order t^(2l), and mean ADDITIONAL photon count, only in the B1 model.
Natural exponent zero has value one, including A=l=0. -/
theorem binomial_emission_statistics (A m : ℕ) (hm : 1 ≤ m) (gamma : ℝ) :
    (∀ t : ℝ, ∀ l : Fin (A + 1),
      leadingProbability A m gamma t l =
        (Nat.choose A l.val : ℝ) * Real.cos (gamma * Real.sqrt m * t) ^ (2 * (A - l.val)) *
          Real.sin (gamma * Real.sqrt m * t) ^ (2 * l.val) ∧
      leadingProbability A m gamma t l =
        (Nat.choose A l.val : ℝ) *
          (1 - Real.sin (gamma * Real.sqrt m * t) ^ 2) ^ (A - l.val) *
          (Real.sin (gamma * Real.sqrt m * t) ^ 2) ^ l.val) ∧
    (∀ t : ℝ, (∑ l : Fin (A + 1), leadingProbability A m gamma t l) = 1 ∧
      (∑ l : Fin (A + 1), (l.val : ℝ) * leadingProbability A m gamma t l) =
        A * Real.sin (gamma * Real.sqrt m * t) ^ 2) ∧
    (∀ l : Fin (A + 1),
      Asymptotics.IsBigO (nhds (0 : ℝ))
        (fun t : ℝ => leadingProbability A m gamma t l)
        (fun t : ℝ => t ^ (2 * l.val))) := by sorry

end QAlgorithms.Papers.Independent.Intake100.P37

end

