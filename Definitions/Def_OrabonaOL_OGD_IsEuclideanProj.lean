import Mathlib

namespace OrabonaOL.OGD

/-- **Euclidean projection onto a set, as an argmin predicate.**
Orabona, A Modern Introduction to Online Learning, arXiv:1912.13213v10, p. 12 (PDF p. 24),
sentence before Proposition 2.11 and line 5 of Algorithm 2.1:
"the unique point `Π_V(x) := argmin_{y ∈ V} ‖x − y‖₂`".

`IsEuclideanProj V z p` says that `p ∈ V` and `p` minimizes `y ↦ ‖z − y‖₂` over `V`.

**Formalization Note.** The ambient space is `ℝ^d = EuclideanSpace ℝ (Fin d)` with the
Euclidean norm. The projection is encoded as a predicate instead of a function, so that no
junk value is produced when the argmin does not exist. For a non-empty closed convex `V` a
point `p` with `IsEuclideanProj V z p` exists and is unique (Mathlib
`exists_norm_eq_iInf_of_complete_convex` and `norm_eq_iInf_iff_real_inner_le_zero`), so
"every `p` with `IsEuclideanProj V z p`" is exactly the book's `Π_V(z)`. -/
def IsEuclideanProj {d : ℕ} (V : Set (EuclideanSpace ℝ (Fin d)))
    (z p : EuclideanSpace ℝ (Fin d)) : Prop :=
  p ∈ V ∧ ∀ y ∈ V, ‖z - p‖ ≤ ‖z - y‖

end OrabonaOL.OGD
