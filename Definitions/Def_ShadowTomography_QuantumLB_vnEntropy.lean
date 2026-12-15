import Mathlib

namespace ShadowTomography.QuantumLB

/-- Von Neumann entropy in bits, `S(ρ) = ∑ₓ λₓ log₂(1/λₓ) = −∑ₓ λₓ log₂ λₓ` over the
eigenvalues `λₓ` of a Hermitian `ρ` (with `0 log 0 = 0`, since `Real.logb 2 0 = 0`).
On a non-Hermitian matrix it is `0`; every use is on a density operator. -/
noncomputable def vnEntropy {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : ℝ :=
  if h : ρ.IsHermitian then -∑ x, h.eigenvalues x * Real.logb 2 (h.eigenvalues x) else 0

end ShadowTomography.QuantumLB
