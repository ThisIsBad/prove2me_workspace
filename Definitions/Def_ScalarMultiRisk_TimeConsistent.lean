import Mathlib
import Definitions.Def_ScalarMultiRisk_LinftyFull

open MeasureTheory

namespace ScalarMultiRisk

/-- **Time consistency.** arXiv:1807.10694v5, Definition 4.13, p.24: for all times `t < s` and
`X, Y ∈ L∞(ℝ^d)`, `π^S_s(X) ≤ π^S_s(Y) ⇒ π^S_t(X) ≤ π^S_t(Y)`, the inequalities being a.s.

**Formalization Note.** Written for a family of `EReal`-valued maps on `L∞(E)`:
`E = Fin d → ℝ`, `r = π^S` is Definition 4.13, and `E = ℝ`, `r = φ^S` is the usual univariate
notion of Proposition 4.14. -/
def TimeConsistent {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {E : Type*} [NormedAddCommGroup E]
    (B : FilteredSpace Ω T) (r : Fin (T + 1) → (Ω → E) → Ω → EReal) : Prop :=
  ∀ t s : Fin (T + 1), t < s →
    ∀ X ∈ LinftyFull B (Fin.last T), ∀ Y ∈ LinftyFull B (Fin.last T),
      r s X ≤ᵐ[B.P] r s Y → r t X ≤ᵐ[B.P] r t Y

end ScalarMultiRisk
