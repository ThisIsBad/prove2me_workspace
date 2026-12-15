import Mathlib

namespace TensorAHPE

/-- **Proper closed convex extended-real function.**
Jiang, Wang & Zhang, *An Optimal High-Order Tensor Method for Convex Optimization*,
arXiv:1812.06557v3, Eq. (1.1), p.2 ("h is convex but possibly non-smooth") and §2, p.6
("a proper closed convex function h").

`IsProperClosedConvex h` says: `h` never takes the value `−∞`, `h` is not identically `+∞`,
`h` is lower semicontinuous (closed), and the epigraph `{(x, t) : h x ≤ t}` is convex.

**Formalization Note.** The function is valued in `EReal`, so `h` may take the value `+∞` (an
indicator of a convex set, for instance). "Closed" is lower semicontinuity of `h : E → EReal`,
equivalently closedness of its epigraph. Convexity of an extended-real function is convexity of
its epigraph in `E × ℝ`. -/
def IsProperClosedConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → EReal) : Prop :=
  (∀ x, h x ≠ ⊥) ∧ (∃ x, h x ≠ ⊤) ∧ LowerSemicontinuous h ∧
    Convex ℝ {p : E × ℝ | h p.1 ≤ (p.2 : EReal)}

end TensorAHPE
