import Mathlib
import Definitions.Def_QAlgorithms_Defs_MatrixMapPositivity

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, §4.4.1,
Definition 4.4.3 (Quantum Channel), p. 150, with Criterion 4.4.1 (Linearity, p. 149),
Definition 4.4.2 (Completely Positive Map, p. 150) and Criterion 4.4.3 (Trace Preservation, p. 150).
-/

namespace WildeQIT.EntBreaking

open scoped Matrix

/-- **Definition 4.4.3 (Quantum Channel)**, Wilde, *From Classical to Quantum Shannon Theory*,
arXiv:1106.1445v8, p. 150: "A quantum channel is a linear, completely positive, trace preserving
map". A map `N : L(ℋ_A) → L(ℋ_B)` is a `ℂ`-linear map `Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ`
(Criterion 4.4.1); it is a quantum channel when

1. it is completely positive (Definition 4.4.2, p. 150): `id_R ⊗ N` is a positive map for a
   reference system `R` of every finite size; this is `QAlgorithms.Entanglement.IsCompletelyPositive`,
   whose reference is the first tensor factor `Fin r × a`, as in the book's (4.180)–(4.184);
2. it is trace preserving on all operators (Criterion 4.4.3, p. 150): `Tr{N(X)} = Tr{X}` for every
   `X ∈ L(ℋ_A)`.

**Formalization Note.** Hilbert spaces are finite dimensional (the book's setting): operators on
`ℋ_A` are complex matrices indexed by a finite type `a`. Linearity is carried by the type of `N`.
Every finite-dimensional reference space is isomorphic to `ℂ^r` for some `r`, so quantifying over
`Fin r` covers a reference of arbitrary size. -/
def IsQuantumChannel {a b : Type} [Fintype a] [Fintype b]
    (N : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ) : Prop :=
  QAlgorithms.Entanglement.IsCompletelyPositive N ∧ ∀ X : Matrix a a ℂ, (N X).trace = X.trace

end WildeQIT.EntBreaking
