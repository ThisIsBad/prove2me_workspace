import Mathlib

namespace DCAExtrap

/-- **The previous iterate** `x^{k−1}` (Phan–Le Thi, arXiv:2106.04743v1, Algorithm 1, p.5):
Algorithm 1 is initialised with `x^0 = x^{−1}`, so `prev x 0 = x 0` and `prev x (k+1) = x k`.

**Formalization Note.** The iterates are `x : ℕ → E` with `x k = x^k` for `k ≥ 0`; the
convention `x^{−1} := x^0` is built into this function. -/
def prev {E : Type*} (x : ℕ → E) : ℕ → E
  | 0 => x 0
  | k + 1 => x k

end DCAExtrap
