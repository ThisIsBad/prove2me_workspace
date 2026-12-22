import Mathlib

namespace WildeQIT.QMemory

/-- **Quantum entropy** (Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8,
Definition 11.1.1, p. 320): for a density operator `ρ`, `H(ρ) ≡ −Tr{ρ log ρ}` (11.1).

**Formalization Note** Operators on a finite-dimensional Hilbert space are complex matrices
indexed by a finite type. The logarithm is base 2 (bits), the book's convention, and `log ρ` is
the continuous functional calculus `cfc (Real.logb 2) ρ`; since `Real.logb 2 0 = 0`, this is the
logarithm on the support of `ρ`, so the convention `0 log 0 = 0` holds. On a non-Hermitian
matrix `cfc` returns `0`, so the value there is `0`; the entropy is only applied to density
operators. -/
noncomputable def vonNeumann {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : ℝ :=
  -(Matrix.trace (ρ * cfc (Real.logb 2) ρ)).re

end WildeQIT.QMemory
