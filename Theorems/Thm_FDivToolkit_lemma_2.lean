import Definitions.Def_FDivToolkit_IsRefModel
import Definitions.Def_FDivToolkit_Cond5
import Definitions.Def_FDivToolkit_Cond7

open Filter

namespace FDivToolkit

/-- Lemma 2, Kruse, Schneider & Schweizer, SSRN 3680475 (Aug 25, 2020), p.9. (i) Condition (7) is
sufficient for condition (5). (ii) If `f` satisfies (7) and a second reference model `f̂` satisfies
(8), `lim sup_{|x|→∞} f̂(x)/f(x) < ∞`, then `f̂` satisfies (7) as well.

**Formalization Note.** (8) is written without a quotient, as `f̂ x ≤ C * f x` eventually for
`|x| → ∞`, so Lean's `x / 0 = 0` plays no role. -/
theorem lemma_2 {H f : ℝ → ℝ} (hH : IsAdmissibleH H) (hf : IsRefModel f) :
    (Cond7 H f → Cond5 H f) ∧
    ∀ fhat : ℝ → ℝ, IsRefModel fhat → Cond7 H f →
      (∃ C : ℝ, ∀ᶠ x in cocompact ℝ, fhat x ≤ C * f x) → Cond7 H fhat := by sorry

end FDivToolkit

