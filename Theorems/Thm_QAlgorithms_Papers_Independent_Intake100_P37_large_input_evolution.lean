import Definitions.Def_QAlgorithms_Papers_Independent_Intake100_P37

noncomputable section

namespace QAlgorithms.Papers.Independent.Intake100.P37

open QAlgorithms

open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF pp.9-10 Eqs.(B1),(B2): B2 exactly exponentiates the specified leading
model. Fixed-A convergence of the RESCALED generator pins the large-m reading;
no fixed-time convergence of the rapidly oscillating physical evolution is asserted. -/
theorem large_input_evolution (A m : ℕ) (hm : 1 ≤ m) (gamma t : ℝ) :
    (∀ l : Fin (A + 1), leadingAmplitude A m gamma t l =
      (-Complex.I) ^ l.val * (Real.sqrt (Nat.choose A l.val : ℝ) : ℂ) *
        (Real.cos (gamma * Real.sqrt m * t) : ℂ) ^ (A - l.val) *
        (Real.sin (gamma * Real.sqrt m * t) : ℂ) ^ l.val) ∧
    (∀ k l : Fin (A + 1),
      Filter.Tendsto
        (fun n : ℕ => ((Real.sqrt n : ℂ)⁻¹) * emissionTransfer A n gamma k l)
        Filter.atTop (nhds (leadingTransfer A 1 gamma k l))) := by sorry

end QAlgorithms.Papers.Independent.Intake100.P37

end

