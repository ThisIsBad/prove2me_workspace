import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P21

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P21

open scoped Matrix ComplexConjugate

open Filter

open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P03
  (PureEnsemble convexRoof pureConcurrence concurrence SchmidtData schmidtVector)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF p.6, (3.6)--(3.7), corrected: V=UA-transpose times UB.
Printed unrestricted equality iff V is scalar fails for zero Schmidt probabilities;
the common phase is required exactly on their positive support. -/
theorem fidelity_maximization (d : ℕ) (hd : 2 ≤ d) (mu : SchmidtProbabilities d)
    (UA UB : Matrix.unitaryGroup (Fin d) ℂ) :
    let V := (UA : Matrix (Fin d) (Fin d) ℂ)ᵀ * (UB : Matrix (Fin d) (Fin d) ℂ)
    maximallyEntangledOverlap (pureDensity (act (Matrix.kronecker (UA : Matrix (Fin d) (Fin d) ℂ)
      (UB : Matrix (Fin d) (Fin d) ℂ)) (canonicalVector mu))) = fidelityProfile mu V ∧
    fidelityProfile mu V ≤ fidelityProfile mu 1 ∧
    (fidelityProfile mu V = fidelityProfile mu 1 ↔
      ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ k, 0 < mu.probability k → V k k = z) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P21

end

