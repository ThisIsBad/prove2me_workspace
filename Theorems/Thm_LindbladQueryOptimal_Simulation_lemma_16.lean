import Definitions.Def_LindbladQueryOptimal_Simulation_Histories

set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace LindbladQueryOptimal.Simulation

attribute [local instance] Classical.propDecidable Classical.decEq

theorem lemma_16 (n a r : ℕ) (hr : 0 < r) (ha : n ≤ a) (L : Op (Bits n)) (α : ℝ) (O : Op (Bits a))
    (hA : exactAccess L α O (padding n a) (padding n a)) (δ : ℝ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) :

    let R := singleRotation (padding n a) (padding n a) δ
    let P := singleP (padding n a)
    let U := restrictedOracle (r := r) (m := 1) (oracleLift O)
    let A := privateRotation (r := r) R
    let Q := jumpProjection P
    let B := (Complex.I • (1-Q)) * U
    B^2 = -1 + Q + U * Q * U ∧ annihilate B = 0 ∧
      (∀ Z : Op (Valid r 1 (Sum (Bits a) (Bits a))),
        spectral Z ≤ 1 → spectral (annihilate Z) ≤ 1) := by sorry

end LindbladQueryOptimal.Simulation

