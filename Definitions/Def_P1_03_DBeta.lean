import Mathlib
import Definitions.Def_P1_03_homPoly

open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

/-- `D_β P(α₀,β₀)`, entrywise partial derivative in `β`. -/
noncomputable def DBeta (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) (α₀ β₀ : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r c => deriv (fun z => homPoly B α₀ z r c) β₀
end P103
