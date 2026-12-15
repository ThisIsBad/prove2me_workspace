import Mathlib
import Definitions.Def_P1_03_homPoly

open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

/-- `D_α P(α₀,β₀)`, entrywise partial derivative in `α`. -/
noncomputable def DAlpha (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) (α₀ β₀ : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r c => deriv (fun z => homPoly B z β₀ r c) α₀
end P103
