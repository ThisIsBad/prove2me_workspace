import Definitions.Def_FDivToolkit_ball
import Definitions.Def_FDivToolkit_IsAdmissibleH

namespace FDivToolkit

open Classical in
/-- The worst-case density of display (6), Kruse, Schneider & Schweizer, SSRN 3680475
(Aug 25, 2020), Proposition 1, p.8:
`g^wc(x) = 1_{α₁ + α₂x > L} exp(H⁻¹(α₁ + α₂x)) f(x)`, with `L = lim_{y→−∞} H(y)`.

**Formalization Note.** For an admissible `H`, `s > L` is equivalent to `s ∈ Set.range H`, because
that range is the open ray `(L, ∞)`. The range test therefore is the paper's indicator, and `Hinv`
is applied on the range only. -/
noncomputable def gwc (H f : ℝ → ℝ) (α : ℝ × ℝ) (x : ℝ) : ℝ :=
  if α.1 + α.2 * x ∈ Set.range H then Real.exp (Hinv H (α.1 + α.2 * x)) * f x else 0

/-- The two conditions that characterize the worst-case parameters `(α₁, α₂) ∈ ℝ × (0, ∞)` for the
radius `κ` (Kruse, Schneider & Schweizer, SSRN 3680475 (Aug 25, 2020), Proposition 1, p.8):
`g^wc` integrates to `1`, and `D_F(η^wc|ν) = κ`. -/
def IsWcParam (H f : ℝ → ℝ) (κ : ℝ) (α : ℝ × ℝ) : Prop :=
  0 < α.2 ∧ ∫ x, gwc H f α x = 1 ∧ fDiv (Fbar H) f (gwc H f α) = ENNReal.ofReal κ

end FDivToolkit
