import Mathlib

open scoped Matrix ComplexOrder

namespace TomamichelThesis.PurDist

/-- **Sub-normalized states** `S≤(H)`, Tomamichel, *A Framework for Non-Asymptotic Quantum
Information Theory*, arXiv:1203.2142v2, Section 2.2.1, p. 35:
`S≤(H) := {ρ ∈ P(H) : 0 < tr(ρ) ≤ 1}`. The finite-dimensional Hilbert space `H` is `ℂ^n` for a
finite index type `n`; `ρ` is a positive semidefinite matrix. The zero operator is excluded. -/
def IsSubNormalized {n : Type} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ 0 < ρ.trace.re ∧ ρ.trace.re ≤ 1

/-- **Normalized states** `S=(H)`, arXiv:1203.2142v2, Section 2.2.1, p. 35:
`S=(H) := {ρ ∈ P(H) : tr(ρ) = 1}`. -/
def IsNormalized {n : Type} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

end TomamichelThesis.PurDist
