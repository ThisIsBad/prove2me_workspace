import Mathlib

namespace DCAExtrap

/-- **First DC component** (Phan–Le Thi, arXiv:2106.04743v1, (4), p.2): `G(x) := Lφ(x) + g(x)`.

**Formalization Note.** `φ : E → ℝ` is real-valued and `g : E → EReal` may be `+∞`, so `G` is
`EReal`-valued. -/
noncomputable def objG {E : Type*} (φ : E → ℝ) (g : E → EReal) (L : ℝ) (x : E) : EReal :=
  ((L * φ x : ℝ) : EReal) + g x

end DCAExtrap
