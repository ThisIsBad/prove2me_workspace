import Definitions.Def_FDivToolkit_IsAdmissibleH
import Definitions.Def_FDivToolkit_Fh

open Filter Set

namespace FDivToolkit

/-- The lower bound on `F`, Kruse, Schneider & Schweizer, SSRN 3680475 (Aug 25, 2020), proof of
Proposition 3, p.33: if `H` is continuously differentiable on `(ỹ, ∞)` and
`lim sup_{y→∞} H′(y)/H(y) < ∞`, there exist `ȳ, ϵ₁ ∈ (0, ∞)` with `F(y) ≥ ϵ₁ y H(log y)` for all
`y ∈ (ȳ, ∞)`.

**Formalization Note.** `H > 0` on `(0, ∞)`, so the lim sup condition is `H′(y) ≤ C H(y)` for large
`y`. -/
theorem liminf_claim {H : ℝ → ℝ} {ytilde : ℝ} (hH : IsAdmissibleH H) (hy : 1 < ytilde)
    (hC1 : ContDiffOn ℝ 1 H (Ioi ytilde))
    (hC : ∃ C : ℝ, ∀ᶠ y in atTop, deriv H y ≤ C * H y) :
    ∃ ybar : ℝ, 0 < ybar ∧ ∃ ε₁ : ℝ, 0 < ε₁ ∧
      ∀ y : ℝ, ybar < y → ε₁ * y * H (Real.log y) ≤ Fh H y := by sorry

end FDivToolkit

