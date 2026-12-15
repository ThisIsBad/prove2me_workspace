import Mathlib
import Definitions.Def_P1_03_detAlongLine

open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

def IsSimpleEigenvalue (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) (α₀ β₀ : ℂ) : Prop :=
  (α₀, β₀) ≠ (0, 0) ∧ (detAlongLine B α₀ β₀).rootMultiplicity 0 = 1
end P103
