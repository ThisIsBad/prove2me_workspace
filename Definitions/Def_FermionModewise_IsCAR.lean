import Mathlib

open Matrix

namespace FermionModewise

/-- **Canonical anticommutation relations** (Botero–Reznik, *BCS-like Modewise Entanglement of
Fermion Gaussian States*, arXiv:quant-ph/0404176v3, p.3): a family `b : μ → Matrix ι ι ℂ` of
annihilation operators on the finite-dimensional space `ℂ^ι` satisfies
`{b_i, b_j} = 0` and `{b_i, b_j†} = δ_ij`.

**Formalization Note.** Operators are complex matrices on an arbitrary finite type `ι` (any
finite-dimensional representation, not only the Fock space), and `ᴴ` is the adjoint. The
relation `{b_i†, b_j†} = 0` of the page is the adjoint of the first clause and is not repeated.
The mode type `μ` is an arbitrary type with decidable equality (it may be empty). -/
def IsCAR {ι μ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq μ]
    (b : μ → Matrix ι ι ℂ) : Prop :=
  (∀ i j, b i * b j + b j * b i = 0) ∧
    (∀ i j, b i * (b j)ᴴ + (b j)ᴴ * b i = if i = j then 1 else 0)

end FermionModewise
