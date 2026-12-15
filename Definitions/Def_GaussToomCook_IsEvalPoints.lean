import Mathlib

namespace GaussToomCook

/-- **Evaluation points of Gaussian Toom–Cook-k**, Spiizer, Steiner, *Rational and Gaussian long integer multiplication*, manuscript (STOC 2027 submission; sha256 f50b5362…27ad70), §6, p. 13 (PDF 15):
`S ⊂ ℤ[i]² \ {(0,0)}` is a set of `2k − 1` pairs of Gaussian integers that project onto `2k − 1` distinct
points of the projective line `P¹(ℚ(i))`, i.e. no two are scalar multiples of each other over `ℚ(i)^×`.

**Formalization Note.** The set is indexed by `Fin (2k − 1)` (natural-number subtraction; the paper has
`k ∈ ℤ_{>0}`). For nonzero pairs `(x, y)`, `(u, v)`, "not proportional over `ℚ(i)^×`" is equivalent to
`x v − u y ≠ 0`; requiring this for distinct indices also makes the indexing injective, so the image is a
set of exactly `2k − 1` points. -/
def IsEvalPoints (k : ℕ) (S : Fin (2 * k - 1) → GaussianInt × GaussianInt) : Prop :=
  (∀ j, S j ≠ (0, 0)) ∧
    ∀ j j', j ≠ j' → (S j).1 * (S j').2 - (S j').1 * (S j).2 ≠ 0

end GaussToomCook
