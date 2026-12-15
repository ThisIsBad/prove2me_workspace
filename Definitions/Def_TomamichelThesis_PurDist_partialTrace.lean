import Mathlib

open scoped Matrix ComplexOrder

namespace TomamichelThesis.PurDist

/-- The **partial trace** `tr_{H′} : L(H ⊗ H′) → L(H)` over the second factor,
arXiv:1203.2142v2, Section 2.2 (p. 38): with `H = ℂ^n`, `H′ = ℂ^m` and `H ⊗ H′ = ℂ^(n × m)`,
`(tr_{H′} ρ̄)_{ij} = ∑_a ρ̄_{(i,a),(j,a)}`. A state `ρ̄` on `H ⊗ H′` is an **extension** of `ρ`
on `H` when `tr_{H′} ρ̄ = ρ` (p. 38). -/
def partialTrace {n m : Type} [Fintype m] (ρ : Matrix (n × m) (n × m) ℂ) : Matrix n n ℂ :=
  fun i j => ∑ a, ρ (i, a) (j, a)

end TomamichelThesis.PurDist
