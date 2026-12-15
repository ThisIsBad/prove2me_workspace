import Mathlib
import Definitions.Def_P1_03_homPoly

open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

/-- Regular: `det P(α,β)` is not identically zero. -/
def IsRegularHom (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ¬ ∀ α β : ℂ, (homPoly B α β).det = 0
end P103
