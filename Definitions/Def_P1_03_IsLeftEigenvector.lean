import Mathlib
import Definitions.Def_P1_03_homPoly

open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

/-- Left eigenvector: `y ≠ 0` and `y^* P(α₀,β₀) = 0`. -/
def IsLeftEigenvector (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) (α₀ β₀ : ℂ)
    (y : Fin n → ℂ) : Prop :=
  y ≠ 0 ∧ star y ᵥ* homPoly B α₀ β₀ = 0
end P103
