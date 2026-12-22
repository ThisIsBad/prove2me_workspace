import Mathlib
import Definitions.Def_ScaleInvRM_AdOGD

namespace ScaleInvRM

/-- Lemma D.1 (Zhang, Anagnostides and Sandholm, arXiv:2510.04407v3, Lemma D.1, p. 26 (PDF 28)), corrected: the gap is measured at the new point.
If `x(t+1) = Π_X(x(t) + η u)` with `η > 0` and `X` nonempty convex compact, then
`max_{x' ∈ X} ⟨u, x' − x(t+1)⟩ ≤ (D_X/η) ‖x(t+1) − x(t)‖₂`.

**Formalization Note.** The printed left side `max_{x'} ⟨u, x' − x(t)⟩` (gap at the old point) is false
(DISPROOF.md: `X = [0,1]`, `x(t) = 0.9`, `u = 100`, `η = 1`); the printed proof bounds the gap at
`x(t+1)`, which is what is stated. `D_X = diamConst X`; the player index `i` is dropped.
The current point `x(t)` (`xcur`) may be any vector: the paper's `x(t)` is an iterate in `X`, but
the argument uses only the projection's optimality condition, so the statement is the paper's when
`x(t) ∈ X` and more general otherwise (a declared generalization). -/
theorem lemma_D_1 {ι : Type} [Fintype ι] (X : Set (ι → ℝ))
    (hXc : Convex ℝ X) (hXk : IsCompact X) (hXn : X.Nonempty)
    (xcur u xnext : ι → ℝ) (η : ℝ) (hη : 0 < η) (hproj : IsEuclidProj X (xcur + η • u) xnext) :
    sSup ((fun x' : ι → ℝ => dot u (x' - xnext)) '' X) ≤
      diamConst X / η * l2 (xnext - xcur) := by sorry

end ScaleInvRM

