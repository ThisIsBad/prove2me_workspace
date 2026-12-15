import Mathlib

namespace KingDiagonal

/-- King, arXiv:quant-ph/0412046v1, eq. (23), p.6 (also the outer factors of (20)–(21), pp.5–6,
and (25), p.6): the block-diagonal matrix `V = diag(V_1, V_2, …, V_n)` with the blocks `V_i` on the
diagonal and `0` elsewhere. For `V_i : r × s`, `V` is the `(n·r) × (n·s)` matrix with entries
`V_{(i,a),(i',c)} = (V_i)_{a,c}` if `i = i'` and `0` otherwise.

**Formalization Note.** Row and column indices are `n × r` and `n × s` with the block index
first, matching the Kronecker order `A ⊗ B` of the paper (`(A ⊗ₖ B) (i,a) (j,b) = A i j * B a b`).
In (23) the blocks are `V_i : m × nm` (the page's `k × kn`), so `V` is `nm × n²m`. -/
def blockDiag {n r s : Type*} [DecidableEq n] (V : n → Matrix r s ℂ) :
    Matrix (n × r) (n × s) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then V p.1 p.2 q.2 else 0

end KingDiagonal
