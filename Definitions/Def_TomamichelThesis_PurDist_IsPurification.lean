import Mathlib
import Definitions.Def_TomamichelThesis_PurDist_partialTrace

open scoped Matrix ComplexOrder

namespace TomamichelThesis.PurDist

/-- The rank-one operator `|φ⟩⟨φ|` of a vector `φ ∈ ℂ^k`, entries `φ_i conj(φ_j)`. For a vector
`φ ∈ H ⊗ H′` the thesis writes `φ` for this operator (e.g. `P(φ, ϑ)`, p. 52). -/
def pureOp {k : Type} (φ : k → ℂ) : Matrix k k ℂ :=
  Matrix.vecMulVec φ (star φ)

/-- **Purification**, arXiv:1203.2142v2, Section 2.2 (p. 38): a vector `|φ⟩ ∈ H ⊗ H′` is a
purification of `ρ` on `H` when `tr_{H′} |φ⟩⟨φ| = ρ`. (No normalization of `φ` is imposed:
`‖φ‖² = tr ρ`, so sub-normalized states have sub-normalized purifications.) -/
def IsPurification {n m : Type} [Fintype m] (φ : n × m → ℂ) (ρ : Matrix n n ℂ) : Prop :=
  partialTrace (pureOp φ) = ρ

end TomamichelThesis.PurDist
