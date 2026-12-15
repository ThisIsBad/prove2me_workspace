import Definitions.Def_LindbladQueryOptimal_Simulation_Local

set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace LindbladQueryOptimal.Simulation

attribute [local instance] Classical.propDecidable Classical.decEq

theorem proposition_12 (n a : ℕ) (L : Op (Bits n)) (α : ℝ) (O : Op (Bits a))
      (ha : n ≤ a) (hA : exactAccess L α O (padding n a) (padding n a)) (δ : ℝ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) :
    nu δ = δ / (1 + Real.sqrt (1-δ))^2 ∧
    rotation (padding n a) (padding n a) δ *
      Matrix.fromRows (Matrix.fromRows (1 : Op (Bits n)) (0 : Op (Bits n)))
        (oracleLift O * catalyst L α δ O (padding n a) (padding n a)) =
      Matrix.fromRows (Matrix.fromRows (K0 L α δ) (K1 L α δ))
        (catalyst L α δ O (padding n a) (padding n a)) := by sorry

end LindbladQueryOptimal.Simulation

