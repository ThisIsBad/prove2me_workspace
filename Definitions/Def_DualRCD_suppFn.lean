import Mathlib
import Definitions.Def_VectorSpaceOpt_support_functional

namespace DualRCD

/-- The support function `supp_X(y) := max_{x ∈ X} ⟨y, x⟩` (Necoara & Fercoq, arXiv:1911.06014v1,
Notation, p.4), valued in `EReal`.

**Formalization Note.** This is the published `VectorSpaceOpt_support_functional` at the functional
`⟨y, ·⟩`. It is `+∞` when `⟨y, ·⟩` is unbounded above on `X`, which is why the dual function is
`EReal`-valued, and `⊥` for empty `X`, a case that Slater's condition excludes. -/
noncomputable def suppFn {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : EReal :=
  VectorSpaceOpt_support_functional X (innerSL ℝ y)

end DualRCD
