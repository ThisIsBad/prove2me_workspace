import Mathlib

namespace KingDiagonal

/-- King, arXiv:quant-ph/0412046v1, eq. (10), p.4: for a matrix `ρ` on `C^n ⊗ C^k`, viewed as
an `n × n` block matrix with `k × k` blocks `(ρ)_{ij}`, `α_i = Tr (ρ)_{ii}`.

**Formalization Note.** Matrices on `C^{kn}` are `Matrix (n × k) (n × k) ℂ` with the block index
first: the block `(ρ)_{ij}` is `fun a b => ρ (i, a) (j, b)`. `α_i` is returned as a real number,
the real part of the (for a state, real and nonnegative) trace of the `i`-th diagonal block. -/
noncomputable def alpha {n k : Type*} [Fintype k] (ρ : Matrix (n × k) (n × k) ℂ) (i : n) : ℝ :=
  (∑ a : k, ρ (i, a) (i, a)).re

end KingDiagonal
