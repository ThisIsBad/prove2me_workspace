import Mathlib

open scoped ComplexOrder

namespace WildeQIT.QMemory

/-- **POVM** (Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8,
Definition 4.2.1, used in §§11.1.2 and 11.9.3): a finite family `{Λ_x}` of positive
semi-definite operators with `∑_x Λ_x = I`.

**Formalization Note** The outcome set is a finite type `x`; operators are complex matrices
indexed by the finite type `a`. -/
def IsPOVM {a x : Type} [Fintype a] [DecidableEq a] [Fintype x]
    (Λ : x → Matrix a a ℂ) : Prop :=
  (∀ i, (Λ i).PosSemidef) ∧ ∑ i, Λ i = 1

end WildeQIT.QMemory
