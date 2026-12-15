import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, §4.2.1 (POVM formalism),
used in §16.2, p. 487 ("Bob performs some measurement described by a POVM {Λ_m}_{m∈M}").
-/

open Matrix
open scoped ComplexOrder

namespace WildeQIT.Packing

/-- **POVM** (Wilde, arXiv:1106.1445v8, §4.2.1; used in §16.2, p. 487). A family `{Λ_m}_{m ∈ ι}`
of operators on a finite-dimensional Hilbert space is a positive operator-valued measure when every
element is positive semi-definite and the elements sum to the identity:
`Λ_m ≥ 0` for all `m`, and `∑_m Λ_m = I`.

**Formalization Note.** Operators are complex matrices indexed by a finite type `n`; the outcome
set `ι` is finite. -/
def IsPOVM {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
    (Λ : ι → Matrix n n ℂ) : Prop :=
  (∀ m, (Λ m).PosSemidef) ∧ ∑ m, Λ m = 1

end WildeQIT.Packing
