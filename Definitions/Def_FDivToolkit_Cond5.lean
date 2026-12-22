import Definitions.Def_FDivToolkit_IsAdmissibleH

open MeasureTheory

namespace FDivToolkit

/-- Condition (5), Kruse, Schneider & Schweizer, SSRN 3680475 (Aug 25, 2020), Proposition 1, p.8:
for all `α ∈ [0, ∞)`, `∫_𝓢 |x| exp(H⁻¹(α|x|)) f(x) dx < ∞`.

**Formalization Note.** `α|x| ≥ 0` lies in the range of an admissible `H`, so `Hinv` is evaluated on
its range. The integrand vanishes off `𝓢`; finiteness of a nonnegative integral is `Integrable`. -/
def Cond5 (H f : ℝ → ℝ) : Prop :=
  ∀ α : ℝ, 0 ≤ α → Integrable fun x => |x| * Real.exp (Hinv H (α * |x|)) * f x

end FDivToolkit
