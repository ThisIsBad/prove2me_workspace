import Mathlib
import Definitions.Def_P1_03_homPoly

open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

/-- An eigenvalue: a pair `(α₀,β₀) ≠ (0,0)` with `det P(α₀,β₀) = 0`
(the line is represented by any nonzero representative). -/
def IsEigenvalue (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) (α₀ β₀ : ℂ) : Prop :=
  (α₀, β₀) ≠ (0, 0) ∧ (homPoly B α₀ β₀).det = 0
end P103
