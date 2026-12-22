import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Lemma 17.3.3, eq. (17.23),
p. 509 (the operator norm `‖·‖_∞`).
-/

open scoped Matrix.Norms.L2Operator

namespace WildeQIT.Covering

/-- **Operator norm** `‖M‖_∞` (Wilde, arXiv:1106.1445v8, eq. (17.23), p. 509): the largest
singular value of `M`, that is, the norm of `M` as an operator between the Euclidean spaces
`ℂⁿ → ℂᵐ`.

**Formalization Note.** Mathlib's `ℓ²`-operator norm on matrices (`Matrix.Norms.L2Operator`),
used here through a definition so that no norm instance on matrices is introduced globally. -/
noncomputable def opNorm {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) : ℝ :=
  ‖M‖

end WildeQIT.Covering
