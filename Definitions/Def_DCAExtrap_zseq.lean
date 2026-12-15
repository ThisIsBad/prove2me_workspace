import Mathlib
import Definitions.Def_DCAExtrap_prev

namespace DCAExtrap

/-- **The paired sequence** `z^k = (x^k, x^{k−1})` (Phan–Le Thi, arXiv:2106.04743v1, proof of
Theorem 3.2, p.8), with `x^{−1} = x^0`.

**Formalization Note.** `z^k` lives in the Euclidean product `WithLp 2 (E × E)`. -/
def zseq {E : Type*} (x : ℕ → E) (k : ℕ) : WithLp 2 (E × E) :=
  WithLp.toLp 2 (x k, prev x k)

end DCAExtrap
