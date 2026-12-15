import Definitions.Def_QAlgorithms_Papers_Independent_Extend50_P15

noncomputable section

open MeasureTheory

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QAlgorithms.Papers.Independent.Extend50.P15

open QAlgorithms.Papers.Independent.Information100.P67 (squaredFidelity)

open QAlgorithms.Papers.Independent.Information100.P56 (normalizedChoi)

open QAlgorithms.Papers.Independent.Information100.P75 (Register)

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

/-- Effective support dimension, Eq.(15) and D3, PDF pp.7,29. Here nR=2r.
The proof's representation bound is independent of the chosen normalized seed, and
therefore in particular applies to A9 and to all repeated-block reference states.
SOURCE CORRECTION: support dimension, not the operator-orbit span printed in D1. -/
theorem reference_support_dimension (d r : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r)
    (psi : EuclideanSpace ℂ ((Register (fun _ : Fin r => d)) × (Register (fun _ : Fin r => d)))) (hpsi : ‖psi‖ = 1) :
    Module.finrank ℂ (referenceOrbitSpan psi) ≤ (r + 1) ^ (d ^ 2 - 1) := by sorry

end QAlgorithms.Papers.Independent.Extend50.P15

end

