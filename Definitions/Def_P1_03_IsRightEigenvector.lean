import Mathlib
import Definitions.Def_P1_03_homPoly

open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

/-- Right eigenvector: `x ≠ 0` and `P(α₀,β₀) x = 0`. -/
def IsRightEigenvector (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) (α₀ β₀ : ℂ)
    (x : Fin n → ℂ) : Prop :=
  x ≠ 0 ∧ homPoly B α₀ β₀ *ᵥ x = 0
end P103
