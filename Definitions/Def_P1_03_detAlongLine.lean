import Mathlib

open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

/-- Simple eigenvalue: `(α₀,β₀) ≠ (0,0)` and the line through `[α₀,β₀]^T` is a zero of
multiplicity one of the binary form `det P(α,β)`. Encoded as: restricted to the affine line
`t ↦ [α₀,β₀]^T + t[-conj β₀, conj α₀]^T` (which meets the line through `[α₀,β₀]^T` at `t = 0`),
`det P` is a polynomial in `t` with a root of multiplicity exactly one at `t = 0`. -/
noncomputable def detAlongLine (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) (α₀ β₀ : ℂ) :
    ℂ[X] :=
  (Matrix.of fun r c => ∑ i : Fin (k + 1),
      (C α₀ + X * C (-(conj β₀))) ^ (i : ℕ) * (C β₀ + X * C (conj α₀)) ^ (k - (i : ℕ)) *
        C (B i r c)).det
end P103
