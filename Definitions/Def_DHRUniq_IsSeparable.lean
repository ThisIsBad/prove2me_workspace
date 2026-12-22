import Mathlib
import Definitions.Def_WildeQIT_IsDensityOperator

open Kronecker
open WildeQIT (IsDensityOperator)

namespace DHRUniq

/-- **Separable state** (Donald, Horodecki, Rudolph, *The uniqueness theorem for entanglement measures*, arXiv:quant-ph/0105017v2, Definition 1, p. 3): a density operator `ϱ` on `H^A ⊗ H^B` is
separable if there exist a sequence `(r_i)` of positive real numbers and sequences `(ϱ_i^A)`,
`(ϱ_i^B)` of density operators on `H^A` and `H^B` with `ϱ = ∑_i r_i ϱ_i^A ⊗ ϱ_i^B`, the sum
converging in trace class norm.

**Formalization Note** A sequence is a family over a countable index type (finite or infinite).
All norms on a finite-dimensional space define the same topology, and a series of positive
operators that converges does so unconditionally, so `HasSum` for the entrywise topology of
`Matrix` is convergence in trace class norm. The published `WildeQIT.IsSeparable` allows only
finite sums and is not this definition. -/
def IsSeparable {a b : Type} [Fintype a] [Fintype b] (σ : Matrix (a × b) (a × b) ℂ) : Prop :=
  IsDensityOperator σ ∧
    ∃ (ι : Type) (_ : Countable ι) (r : ι → ℝ) (ρA : ι → Matrix a a ℂ) (ρB : ι → Matrix b b ℂ),
      (∀ i, 0 < r i) ∧ (∀ i, IsDensityOperator (ρA i)) ∧ (∀ i, IsDensityOperator (ρB i)) ∧
        HasSum (fun i => (r i : ℂ) • (ρA i ⊗ₖ ρB i)) σ

end DHRUniq
