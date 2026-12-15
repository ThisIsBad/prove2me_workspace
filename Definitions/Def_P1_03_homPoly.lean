import Mathlib

open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

/-- (1.3): the homogeneous matrix polynomial `P(α,β) = ∑_{i=0}^k α^i β^{k-i} B_i` of grade `k`. -/
noncomputable def homPoly (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) (α β : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑ i : Fin (k + 1), (α ^ (i : ℕ) * β ^ (k - (i : ℕ))) • B i
end P103
