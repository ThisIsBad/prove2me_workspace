import Mathlib
import Definitions.Def_DCAExtrap_prev

namespace DCAExtrap

/-- **The extrapolated point** (Phan–Le Thi, arXiv:2106.04743v1, Algorithm 1 step 1, p.5):
`y^k = x^k + β_k (x^k − x^{k−1})`, with `x^{−1} = x^0` (`prev`). -/
def extrap {E : Type*} [AddCommGroup E] [Module ℝ E] (x : ℕ → E) (β : ℕ → ℝ) (k : ℕ) : E :=
  x k + β k • (x k - prev x k)

end DCAExtrap
