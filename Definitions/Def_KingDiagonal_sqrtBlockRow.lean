import Mathlib

namespace KingDiagonal

/-- King, arXiv:quant-ph/0412046v1, eq. (16), p.5: `V_1, …, V_n` are the block rows of the square
root of `(I ⊗ Ψ)(τ)`, i.e. `((I ⊗ Ψ)(τ))^{1/2}` is the column `(V_1; …; V_n)`. Here, for any
matrix `M` on `C^n ⊗ C^m` (block index first), `sqrtBlockRow M i` is the `i`-th block row of
`M^{1/2}`: the `m × nm` matrix with entries `(V_i)_{a, c} = (M^{1/2})_{(i,a), c}`.

**Formalization Note.** `M^{1/2}` is `cfc Real.sqrt M`, the continuous functional calculus; it is
the positive square root when `M` is positive semidefinite, which is the case where the paper uses
it (`M = (I ⊗ Ψ)(τ)`). The page writes `k × kn` with the output dimension of `Ψ` equal to `k`; here
the output index type `m` is arbitrary. -/
noncomputable def sqrtBlockRow {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (M : Matrix (n × m) (n × m) ℂ) (i : n) : Matrix m (n × m) ℂ :=
  Matrix.of fun a c => (cfc Real.sqrt M) (i, a) c

end KingDiagonal
