import Mathlib
import Definitions.Def_DCAExtrap_bregman
import Definitions.Def_DCAExtrap_objF

namespace DCAExtrap

/-- **The auxiliary function Φ** (Phan–Le Thi, arXiv:2106.04743v1, (24), p.8):
`Φ(x, y) = F(x) + (1 + δ)L/2 · D_φ(y, x)` on pairs `(x, y) ∈ E × E`.

**Formalization Note.** Pairs live in `WithLp 2 (E × E)`, the Euclidean product, whose norm is
`‖(x, y)‖ = (‖x‖² + ‖y‖²)^{1/2}` and whose inner product is the sum of the two inner products
(Mathlib's plain `E × E` has the sup norm and no inner product). Note the argument order
`D_φ(y, x)`: the gradient of `φ` is taken at the first component `x`. `Φ` is `EReal`-valued
because `F` is. -/
noncomputable def lyapunov {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (g : E → EReal) (h : E → ℝ) (φ : E → ℝ) (L δ : ℝ)
    (z : WithLp 2 (E × E)) : EReal :=
  objF f g h z.fst + (((1 + δ) * L / 2 * bregman φ z.snd z.fst : ℝ) : EReal)

end DCAExtrap
