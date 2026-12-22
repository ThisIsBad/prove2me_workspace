import Definitions.Def_FDivToolkit_IsAdmissibleH

open Filter

namespace FDivToolkit

/-- Condition (7), Kruse, Schneider & Schweizer, SSRN 3680475 (Aug 25, 2020), Lemma 2, p.9: for all
`α ∈ (0, ∞)` there exists `ϵ > 0` such that
`lim sup_{|x|→∞} |x|^{2+ϵ} exp(H⁻¹(α|x|)) f(x) < ∞`.

**Formalization Note.** `|x| → ∞` is "the pair of limits `x → ∞` and `x → −∞`" (footnote 8), which is
the filter `cocompact ℝ`. The lim sup of this nonnegative quantity is finite exactly when it is
eventually bounded by a constant `C`. -/
def Cond7 (H f : ℝ → ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → ∃ ϵ : ℝ, 0 < ϵ ∧ ∃ C : ℝ,
    ∀ᶠ x in cocompact ℝ, |x| ^ (2 + ϵ) * Real.exp (Hinv H (α * |x|)) * f x ≤ C

end FDivToolkit
