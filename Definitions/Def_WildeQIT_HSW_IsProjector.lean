import Mathlib

namespace WildeQIT.HSW

/-- Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, §3.4.3 and Lemma
16.3.1 / Corollary 16.5.1, pp. 488–489, 496 ("projectors … project onto subspaces of `H`"):
`P` is an (orthogonal) **projector**, `P = P†` and `P² = P`.

**Formalization Note.** Operators are complex matrices indexed by a finite type. -/
def IsProjector {a : Type} [Fintype a] (P : Matrix a a ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P

end WildeQIT.HSW
