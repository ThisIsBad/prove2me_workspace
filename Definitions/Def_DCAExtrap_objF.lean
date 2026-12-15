import Mathlib

namespace DCAExtrap

/-- **The objective of problem (1)** (Phan–Le Thi, arXiv:2106.04743v1, (1), p.1):
`F(x) := f(x) + g(x) − h(x)`.

**Formalization Note.** `f, h : E → ℝ` are real-valued and `g : E → EReal` may take the value
`+∞`, so `F` is `EReal`-valued; since `f` and `h` are finite no `∞ − ∞` occurs, and `F x = ⊤`
exactly when `g x = ⊤`. -/
noncomputable def objF {E : Type*} (f : E → ℝ) (g : E → EReal) (h : E → ℝ) (x : E) : EReal :=
  ((f x : ℝ) : EReal) + g x - ((h x : ℝ) : EReal)

end DCAExtrap
