import Definitions.Def_FDivToolkit_IsRefModel
import Definitions.Def_FDivToolkit_Cond5
import Definitions.Def_FDivToolkit_Fstar

open MeasureTheory

namespace FDivToolkit

/-- Finiteness of `K`, the conclusion of the chain of inequalities (27), Kruse, Schneider & Schweizer,
SSRN 3680475 (Aug 25, 2020), proof of Proposition 1, p.31: under (5), `K(α₁, α₂) < ∞` for all
`(α₁, α₂) ∈ ℝ²`.

**Formalization Note.** `K` takes values in `(−∞, ∞]` on p.31: its integrand is bounded below by the
`f`-integrable function `α₁ + α₂x`. So `K < ∞` is integrability of the integrand. -/
theorem display_27 {H f : ℝ → ℝ} (hH : IsAdmissibleH H) (hf : IsRefModel f) (h5 : Cond5 H f)
    (α : ℝ × ℝ) : Integrable fun x => Fstar H (α.1 + α.2 * x) * f x := by sorry

end FDivToolkit

