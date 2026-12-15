import Mathlib

open scoped InnerProductSpace

namespace DCAExtrap

/-- **Bregman distance** of the kernel `φ` (Phan–Le Thi, arXiv:2106.04743v1, §3.1, p.5):
`D_φ(x, y) := φ(x) − [φ(y) + ⟨∇φ(y), x − y⟩]`.

**Formalization Note.** `E` is a real inner product space, so `∇φ(y)` is Mathlib's `gradient φ y`.
The argument order is the paper's: the gradient is taken at the second argument `y`. -/
noncomputable def bregman {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E → ℝ) (x y : E) : ℝ :=
  φ x - (φ y + ⟪gradient φ y, x - y⟫_ℝ)

end DCAExtrap
